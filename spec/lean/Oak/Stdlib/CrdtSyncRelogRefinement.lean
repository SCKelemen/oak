import Oak.Stdlib.CrdtSyncReceiveRefinement
import Oak.Stdlib.CrdtVarintRefinement

/-!
# Oak.Stdlib.CrdtSyncRelogRefinement — received deltas and the log

Continues `CrdtSyncReceiveRefinement.lean` over the same extraction
(`stdlib/crdt_sync.oak`): what `sync_relog` stores, and with it the
invariant of the log (`Refines`) across every outcome of `sync_receive_changes`.

* **Reading a record** (`recAt src start`, `recEnd src start`): the record
  at a position of a message as a `Rec` of the model, and the position after
  it, defined through `getV` (`CrdtVarintRefinement.lean`: what the
  extracted `enc_get` reads, independent of the fuel). `sync_item_eq`,
  `sync_skip_some` and `sync_apply_next` tie them to the extracted readers.
* `sync_relog_ok`: on a log with the invariant, `sync_relog` of a record
  that holds an entry and is one `sync_delta_ok` accepts refines `record`
  followed by the least `trim` that fits: the same statement as
  `sync_record_ok`, for a record read from a message.
* `scan_cases`: a message `sync_scan` accepts is a state message, or a
  deltas message whose `hi - lo` records, from the position in the header,
  each hold an entry and are ones `sync_delta_ok` accepts (`WF`). This is
  where the two conditions of `sync_relog_ok` come from: `sync_relog` does
  not check them, `sync_scan_deltas` did.
* `receive_loop2_refines`, `receive_deltas_refines`: the apply loop of
  `sync_receive_deltas` keeps the invariant, with `sync_fits` and
  `sync_apply` opaque except for the position `sync_apply` returns.
* `sync_receive_refines`: every outcome of `sync_receive_changes` keeps the
  invariant of the log.

Not here: what `sync_apply` and `sync_join` store in the state.
-/

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

namespace Oak.Stdlib.Crdt.SyncRefinement

open Oak.Stdlib.Crdt.MergeRefinement
open Oak.Stdlib.Crdt.MutatorRefinement
open Oak.Stdlib.Crdt.VarintRefinement

/-! ## Reading a record from a message -/

/-- What `sync_item` reads at `at_`: three integers, and the position after
them (0 when a read failed). -/
def itemAt (src : Array UInt8) (at_ : UInt32) : SyncItem :=
  ⟨(getV src at_).value, (getV src (getV src at_).next).value,
    (getV src (getV src (getV src at_).next).next).value,
    (getV src (getV src (getV src at_).next).next).next⟩

theorem sync_item_eq (src : Array UInt8) (at_ : UInt32) (fuel : Nat) (hf : 11 ≤ fuel) :
    sync_item src at_ fuel = some (itemAt src at_) := by
  unfold sync_item
  simp only [enc_get_eq _ _ _ hf, Option.bind_eq_bind, Option.bind_some]
  rfl

/-- `sync_entry`: the entry an item denotes. -/
def entryOf (item : SyncItem) : Dotted :=
  ⟨item.key, (item.actor.toUInt32.toUInt64 <<< (48 : UInt64)) ||| (item.seq &&& DOT_SEQ_MAX)⟩

theorem sync_entry_eq (item : SyncItem) (fuel : Nat) : sync_entry item fuel = some (entryOf item) := rfl

/-- The `n` entries read from `at_` on. -/
def entriesAt (src : Array UInt8) : UInt32 → Nat → List Dotted
  | _, 0 => []
  | at_, n + 1 => entryOf (itemAt src at_) :: entriesAt src (itemAt src at_).next n

/-- The position after `n` entries read from `at_` on. -/
def posAfter (src : Array UInt8) : UInt32 → Nat → UInt32
  | at_, 0 => at_
  | at_, n + 1 => posAfter src (itemAt src at_).next n

theorem entriesAt_succ (src : Array UInt8) (at_ : UInt32) (n : Nat) :
    entriesAt src at_ (n + 1) = entryOf (itemAt src at_) :: entriesAt src (itemAt src at_).next n := rfl

theorem posAfter_succ (src : Array UInt8) (at_ : UInt32) (n : Nat) :
    posAfter src at_ (n + 1) = posAfter src (itemAt src at_).next n := rfl

theorem entriesAt_length (src : Array UInt8) (n : Nat) : ∀ at_, (entriesAt src at_ n).length = n := by
  induction n with
  | zero => intro _; rfl
  | succ n ih => intro at_; simp [entriesAt, ih]

/-- The number of entries a record head announces: the removed ones, and
one more when the low bit says there is a new entry. -/
def itemsOf (v : UInt64) : Nat := ((v >>> (1 : UInt64)) + (v &&& (1 : UInt64))).toNat

theorem itemsOf_eq (v : UInt64) : itemsOf v = v.toNat / 2 + v.toNat % 2 := by
  have h1 : (v >>> (1 : UInt64)).toNat = v.toNat / 2 := by
    rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; rfl
  have h2 : (v &&& (1 : UInt64)).toNat = v.toNat % 2 := by
    rw [UInt64.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod _ 1
  have := v.toNat_lt
  unfold itemsOf
  rw [UInt64.toNat_add, h1, h2]
  exact Nat.mod_eq_of_lt (by omega)

theorem live_iff (v : UInt64) : ((v &&& (1 : UInt64)) == (1 : UInt64)) = true ↔ v.toNat % 2 = 1 := by
  have h2 : (v &&& (1 : UInt64)).toNat = v.toNat % 2 := by
    rw [UInt64.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod _ 1
  rw [beq_iff_eq]
  constructor
  · intro h; rw [← h2, h]; rfl
  · intro h; apply UInt64.toNat.inj; rw [h2, h]; rfl

/-- A record as its entries in message order: the new entry first when the
head's low bit is set. -/
def recOfList (live : Bool) (es : List Dotted) : Rec :=
  if live then ⟨es.head?, es.tail⟩ else ⟨none, es⟩

theorem recOfList_size (live : Bool) (es : List Dotted) (hl : live = true → es ≠ []) :
    (recOfList live es).size = es.length := by
  cases live with
  | false => simp [recOfList, Rec.size]
  | true =>
    cases es with
    | nil => exact absurd rfl (hl rfl)
    | cons e es => simp [recOfList, Rec.size]; omega

theorem slotsOf_recOfList (n : UInt64) (live : Bool) (es : List Dotted) (q : Nat) (hq : q < es.length) :
    (slotsOf n (recOfList live es))[q]? =
      some ⟨if live = true ∧ q = 0 then n ||| SYNC_LIVE else n, (es.getD q default).key,
        (es.getD q default).dot⟩ := by
  cases live with
  | false =>
    simp only [recOfList, slotsOf, Bool.false_eq_true, ↓reduceIte, Option.toList_none, List.map_nil,
      List.nil_append, false_and]
    rw [List.getElem?_map, List.getElem?_eq_getElem hq]
    simp [deadSlot, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq]
  | true =>
    cases es with
    | nil => simp at hq
    | cons e es =>
      cases q with
      | zero => simp [recOfList, slotsOf, liveSlot]
      | succ q =>
        simp only [List.length_cons, Nat.add_lt_add_iff_right] at hq
        simp [recOfList, slotsOf, deadSlot, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq]

/-- **The record at `start` of a message**: what the head and the entries
after it say, read with the extracted `enc_get`. -/
def recAt (src : Array UInt8) (start : UInt32) : Rec :=
  recOfList ((getV src start).value &&& (1 : UInt64) == (1 : UInt64))
    (entriesAt src (getV src start).next (itemsOf (getV src start).value))

/-- The position after the record at `start` (`sync_skip`). -/
def recEnd (src : Array UInt8) (start : UInt32) : UInt32 :=
  posAfter src (getV src start).next (itemsOf (getV src start).value)

theorem recAt_size (src : Array UInt8) (start : UInt32) :
    (recAt src start).size = itemsOf (getV src start).value := by
  unfold recAt
  rw [recOfList_size, entriesAt_length]
  intro hl
  have := (live_iff _).mp hl
  have h2 := itemsOf_eq (getV src start).value
  intro he
  have := congrArg List.length he
  rw [entriesAt_length] at this
  simp at this
  omega

/-! ## `sync_relog` -/

/-- The store loop of `sync_relog`: the entries read from `at_` on go to the
slots from `to` on, the first under `log.next ||| mark`, the others under
`log.next`. -/
theorem relog_loop (log : SyncLog) (src : Array UInt8) (items : UInt64) (fuel : Nat) :
    ∀ (slots : Array SyncSlot) (to at_ : UInt32) (mark j : UInt64), j.toNat ≤ items.toNat →
    to.toNat + (items.toNat - j.toNat) ≤ slots.size → slots.size < 2 ^ 32 →
    items.toNat - j.toNat + 12 ≤ fuel →
    ∃ out to' at' mark' j', sync_relog.loop1 slots log src items to at_ mark j fuel =
        some (out, to', at', mark', j') ∧
      out.size = slots.size ∧ to'.toNat = to.toNat + (items.toNat - j.toNat) ∧
      ∀ p, out.getD p default =
        if to.toNat ≤ p ∧ p < to.toNat + (items.toNat - j.toNat)
        then ⟨if p = to.toNat then log.next ||| mark else log.next,
          ((entriesAt src at_ (items.toNat - j.toNat)).getD (p - to.toNat) default).key,
          ((entriesAt src at_ (items.toNat - j.toNat)).getD (p - to.toNat) default).dot⟩
        else slots.getD p default := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ hf; omega
  | succ fuel ih =>
    intro slots to at_ mark j hj hroom hs hf
    unfold sync_relog.loop1
    by_cases hlt : j.toNat < items.toNat
    · have hcd : decide (j < items) = true := decide_eq_true (UInt64.lt_iff_toNat_lt.mpr hlt)
      have hilt := items.toNat_lt
      have hj1 := toNat_succ64 j (by omega)
      have ht1 := toNat_succ to (by omega)
      simp only [hcd, ↓reduceIte, sync_item_eq src at_ fuel (by omega), sync_entry_eq, Option.bind_eq_bind,
        Option.bind_some]
      obtain ⟨out, to', at', mark', j', heq, hsz, hto, hread⟩ := ih
        (slots.setIfInBounds to.toNat ⟨log.next ||| mark, (entryOf (itemAt src at_)).key,
          (entryOf (itemAt src at_)).dot⟩) (to + 1) (itemAt src at_).next 0 (j + 1) (by omega)
        (by rw [Array.size_setIfInBounds]; omega) (by rw [Array.size_setIfInBounds]; exact hs) (by omega)
      refine ⟨out, to', at', mark', j', heq, by rw [hsz, Array.size_setIfInBounds], by omega, fun p => ?_⟩
      obtain ⟨d, hd⟩ : ∃ d, items.toNat - j.toNat = d + 1 := ⟨items.toNat - j.toNat - 1, by omega⟩
      have hd' : items.toNat - (j + 1).toNat = d := by omega
      rw [hread p, ht1, hd', hd, getD_set]
      simp only [entriesAt]
      by_cases hp : to.toNat + 1 ≤ p ∧ p < to.toNat + 1 + d
      · rw [if_pos hp, if_pos (show to.toNat ≤ p ∧ p < to.toNat + (d + 1) by omega),
          if_neg (show ¬ p = to.toNat by omega)]
        obtain ⟨q, hq⟩ : ∃ q, p - to.toNat = q + 1 := ⟨p - to.toNat - 1, by omega⟩
        have hq' : p - (to.toNat + 1) = q := by omega
        rw [hq, hq', List.getD_cons_succ]
        simp
      · rw [if_neg hp]
        by_cases hpa : to.toNat = p
        · rw [if_pos (show to.toNat = p ∧ to.toNat < slots.size by omega),
            if_pos (show to.toNat ≤ p ∧ p < to.toNat + (d + 1) by omega), if_pos hpa.symm]
          subst hpa
          simp
        · rw [if_neg (show ¬ (to.toNat = p ∧ to.toNat < slots.size) by omega),
            if_neg (show ¬ (to.toNat ≤ p ∧ p < to.toNat + (d + 1)) by omega)]
    · have hcd : decide (j < items) = false :=
        decide_eq_false (fun hh => hlt (UInt64.lt_iff_toNat_lt.mp hh))
      simp only [hcd, Bool.false_eq_true, ↓reduceIte]
      refine ⟨slots, to, at_, mark, j, rfl, rfl, by omega, fun p => ?_⟩
      rw [if_neg (by omega)]

variable {slots : Array SyncSlot} {log : SyncLog} {m : Model}

/-- **`sync_relog` denotes `record`, then the least `trim` that fits.** On
a log with the invariant and a sequence number left, the record at `start`
of a message, when it holds an entry and is one `sync_delta_ok` would
accept, is logged as the change `next`: the result refines the model after
`record` and `k` `trim` steps and so has the invariant, what is left fits
the storage, and `k` is the least number for which it does. With `k` one
more than the number of records the record itself does not fit and the log
is cut. The two conditions on the record are what `sync_scan_deltas`
checked (`scan_wf` below); `sync_relog` does not check them again. -/
theorem sync_relog_ok (h : Refines slots log m) (src : Array UInt8) (start : UInt32)
    (h0 : 0 < (recAt src start).size) (hok : (recAt src start).ok = true) (hmax : m.next < 2 ^ 63 - 1)
    (fuel : Nat) (hf : slots.size + 14 ≤ fuel) :
    ∃ k log' out, sync_relog slots log src start fuel = some (log', out) ∧
      Refines out log' ((m.record (recAt src start)).trim k) ∧ k ≤ m.recs.length + 1 ∧
      out.size = slots.size ∧ slen ((m.recs ++ [recAt src start]).drop k) ≤ slots.size ∧
      (k = 0 ∨ slots.size < slen ((m.recs ++ [recAt src start]).drop (k - 1))) := by
  have hsize := recAt_size src start
  have hN := size_toUInt32 slots h.size
  have hNN : slots.size.toUInt32.toUInt64.toNat = slots.size := by rw [UInt32.toNat_toUInt64, hN]
  have hnext1 : (log.next + 1).toNat = m.next + 1 := by
    rw [toNat_succ64 log.next (by rw [h.next]; omega), h.next]
  have hcov := h.covers
  unfold sync_relog
  simp only [enc_get_eq src start fuel (by omega), Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  generalize hv : (getV src start).value = v at *
  generalize hnx : (getV src start).next = nx at *
  have hitems : ((v >>> (1 : UInt64)) + (v &&& (1 : UInt64))).toNat = (recAt src start).size := by
    rw [hsize]; rfl
  by_cases hbig : slots.size < (recAt src start).size
  · have hcd : decide ((v >>> (1 : UInt64)) + (v &&& (1 : UInt64)) > slots.size.toUInt32.toUInt64) = true :=
      decide_eq_true (by
        show slots.size.toUInt32.toUInt64 < _
        rw [UInt64.lt_iff_toNat_lt, hitems, hNN]; exact hbig)
    simp only [hcd, ↓reduceIte, Option.bind_some]
    have hnil : (m.recs ++ [recAt src start]).drop (m.recs.length + 1) = [] :=
      List.drop_eq_nil_of_le (by simp)
    refine ⟨m.recs.length + 1, _, slots, rfl, ?_, Nat.le_refl _, rfl, ?_, Or.inr ?_⟩
    · refine ⟨h.size, Nat.zero_le _, hnext1, by rw [hnext1]; show _ = m.base + (m.recs.length + 1); omega,
        by show m.base + (m.recs.length + 1) + ((m.recs ++ [recAt src start]).drop (m.recs.length + 1)).length
            = m.next + 1; simp; omega,
        by show m.next + 1 ≤ _; omega, ?_, ?_, ?_⟩
      · intro r hr; simp [Model.trim, Model.record, hnil] at hr
      · intro r hr; simp [Model.trim, Model.record, hnil] at hr
      · simp [Model.trim, Model.record, hnil, flat]
    · rw [hnil]; simp [slen]
    · rw [Nat.add_sub_cancel, List.drop_left]; simp [slen]; exact hbig
  · have hcd : decide ((v >>> (1 : UInt64)) + (v &&& (1 : UInt64)) > slots.size.toUInt32.toUInt64) = false :=
      decide_eq_false (by
        show ¬ slots.size.toUInt32.toUInt64 < _
        rw [UInt64.lt_iff_toNat_lt, hitems, hNN]; exact hbig)
    simp only [hcd, Bool.false_eq_true, ↓reduceIte]
    have hneed32 : ((v >>> (1 : UInt64)) + (v &&& (1 : UInt64))).toUInt32.toNat = (recAt src start).size := by
      rw [UInt64.toNat_toUInt32, hitems]
      have := h.size
      exact Nat.mod_eq_of_lt (by omega)
    obtain ⟨k, room, out1, hroom, href, hk, hsz1, hfit, hrn, hmin⟩ := sync_room_spec h
      ((v >>> (1 : UInt64)) + (v &&& (1 : UInt64))).toUInt32 (by rw [hneed32]; omega) fuel (by omega)
    rw [hneed32] at hfit hmin
    rw [hroom]
    simp only [Option.bind_some]
    have hs1 : out1.size < 2 ^ 32 := by rw [hsz1]; exact h.size
    have hrl := href.slots_len
    have hrb : room.base.toNat = m.base + k := href.base
    obtain ⟨out3, at3, p3, mk3, j3, hl3, hsz3, hat3, hread3⟩ := relog_loop log src
      ((v >>> (1 : UInt64)) + (v &&& (1 : UInt64))) fuel out1 room.slots nx
      (if ((v &&& (1 : UInt64)) == (1 : UInt64)) = true then SYNC_LIVE else 0) 0 (Nat.zero_le _)
      (by rw [hsz1, hitems]; show _ + (_ - 0) ≤ _; omega) hs1
      (by rw [hitems]; show _ - 0 + 12 ≤ fuel; omega)
    rw [hl3]
    simp only [Option.bind_some]
    have h00 : (0 : UInt64).toNat = 0 := rfl
    have hI : ((v >>> (1 : UInt64)) + (v &&& (1 : UInt64))).toNat = itemsOf v := rfl
    simp only [h00, Nat.sub_zero, hI] at hat3 hread3
    refine ⟨k, _, out3, rfl, ?_, by omega, by rw [hsz3, hsz1], ?_, ?_⟩
    · rw [trim_record m _ k hk]
      refine ⟨by rw [hsz3]; exact hs1, by rw [hsz3, hsz1]; show at3.toNat ≤ _; omega, hnext1,
        hrb, by show m.base + k + (m.recs.drop k ++ [recAt src start]).length = m.next + 1; simp; omega,
        by show m.next + 1 ≤ _; omega, ?_, ?_, ?_⟩
      · intro r hr
        rcases List.mem_append.mp hr with hr | hr
        · exact h.nonempty r (List.mem_of_mem_drop hr)
        · rw [List.mem_singleton.mp hr]; exact h0
      · intro r hr
        rcases List.mem_append.mp hr with hr | hr
        · exact h.ok r (List.mem_of_mem_drop hr)
        · rw [List.mem_singleton.mp hr]; exact hok
      · show out3.toList.take at3.toNat = flat room.base (m.recs.drop k ++ [recAt src start])
        have hnum : room.base + UInt64.ofNat (m.recs.drop k).length = log.next := by
          apply UInt64.toNat.inj
          have hb := h.bound
          rw [UInt64.toNat_add, UInt64.toNat_ofNat', hrb, List.length_drop, h.next,
            Nat.mod_eq_of_lt (a := m.recs.length - k) (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
        rw [flat_append, hnum]
        have hflen : (flat room.base (m.recs.drop k)).length = room.slots.toNat := by
          rw [flat_length]; exact hrl.symm
        apply take_eq_of_getD out3 default _ (by rw [hsz3, hsz1]; omega)
        · rw [List.length_append, hflen, hat3]; simp [flat, slotsOf_length, hsize]
        · intro p hp
          rw [hread3 p]
          by_cases hlow : p < room.slots.toNat
          · rw [if_neg (show ¬ (room.slots.toNat ≤ p ∧ p < room.slots.toNat + itemsOf v) by omega),
              List.getElem?_append_left (by omega)]
            exact href.slot_at p hlow
          · rw [List.getElem?_append_right (by omega), hflen,
              if_pos (show room.slots.toNat ≤ p ∧ p < room.slots.toNat + itemsOf v by omega)]
            simp only [flat, List.append_nil]
            have hrec : recAt src start = recOfList ((v &&& (1 : UInt64)) == (1 : UInt64))
                (entriesAt src nx (itemsOf v)) := by
              unfold recAt; rw [hv, hnx]
            rw [hrec, slotsOf_recOfList log.next _ _ _ (by rw [entriesAt_length]; omega)]
            congr 2
            cases hl : ((v &&& (1 : UInt64)) == (1 : UInt64)) with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, false_and, UInt64.or_zero, ite_self]
            | true =>
              simp only [↓reduceIte, true_and]
              by_cases hp0 : p = room.slots.toNat
              · rw [if_pos hp0, if_pos (show p - room.slots.toNat = 0 by omega)]
              · rw [if_neg hp0, if_neg (show ¬ p - room.slots.toNat = 0 by omega)]
    · rw [List.drop_append_of_le_length hk, slen_append]
      have := href.slots_len
      simp only [Model.trim] at this
      simp [slen]; omega
    · rcases hmin with hmin | hmin
      · exact Or.inl hmin
      · refine Or.inr ?_
        rw [List.drop_append_of_le_length (by omega), slen_append]
        simp [slen]; omega

/-! ## What `sync_scan` checked -/

theorem enc_get_some (src : Array UInt8) (at_ : UInt32) (fuel : Nat) (r : VarintValue)
    (h : enc_get src at_ fuel = some r) : r = getV src at_ := by
  have hm : ∀ d, enc_get src at_ (fuel + d) = some r := by
    intro d
    induction d with
    | zero => exact h
    | succ d ih => exact enc_get_mono src at_ (fuel + d) r ih
  have := hm 11
  rw [enc_get_eq src at_ (fuel + 11) (by omega)] at this
  exact (Option.some.inj this).symm

theorem sync_item_some (src : Array UInt8) (at_ : UInt32) (fuel : Nat) (it : SyncItem)
    (h : sync_item src at_ fuel = some it) : it = itemAt src at_ := by
  unfold sync_item at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨r1, h1, r2, h2, r3, h3, h4⟩ := h
  have e1 := enc_get_some _ _ _ _ h1
  subst e1
  have e2 := enc_get_some _ _ _ _ h2
  subst e2
  have e3 := enc_get_some _ _ _ _ h3
  subst e3
  simp only [Option.pure_def, Option.some.injEq] at h4
  rw [← h4]; rfl

/-- The sequence-number part of the dot an item denotes is the item's
sequence number, when that is within 48 bits. -/
theorem dseq_entryOf (item : SyncItem) (hs : item.seq ≤ DOT_SEQ_MAX) : dseq (entryOf item).dot = item.seq := by
  have hM : DOT_SEQ_MAX.toNat = 2 ^ 48 - 1 := rfl
  rw [UInt64.le_iff_toNat_le, hM] at hs
  apply UInt64.toNat.inj
  unfold dseq entryOf
  simp only [UInt64.toNat_and, UInt64.toNat_or, hM, Nat.and_two_pow_sub_one_eq_mod, Nat.or_mod_two_pow,
    UInt64.toNat_shiftLeft]
  have h48 : (48 : UInt64).toNat % 64 = 48 := rfl
  rw [h48, Nat.shiftLeft_eq, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 48 ∣ 2 ^ 64), Nat.mul_mod_left,
    Nat.mod_mod, Nat.zero_or]
  exact Nat.mod_eq_of_lt (by omega)

/-- What the entry checks of `sync_scan_deltas` establish: real dots, and
the removed entries strictly increasing. `first` says the next entry is a
record's new entry, which is not compared; `b` is the entry before, with a
zero dot when there is none. -/
def okFrom : Bool → Dotted → List Dotted → Bool
  | _, _, [] => true
  | true, b, e :: es => dseq e.dot != 0 && okFrom false b es
  | false, b, e :: es => (dseq e.dot != 0 && (b.dot == 0 || dless b e)) && okFrom false e es

theorem dseq_zero : dseq 0 = 0 := rfl

theorem okFrom_okDead (es : List Dotted) : ∀ b : Dotted,
    okFrom false b es = okDead (if b.dot = 0 then none else some b) es := by
  induction es with
  | nil => intro b; rfl
  | cons e es ih =>
    intro b
    simp only [okFrom, okDead, ih e]
    by_cases he : e.dot = 0
    · simp [he, dseq_zero]
    · by_cases hb : b.dot = 0
      · simp [he, hb]
      · have hb' : (b.dot == 0) = false := beq_eq_false_iff_ne.mpr hb
        simp [he, hb, hb']

theorem ok_recOfList (live : Bool) (es : List Dotted) : (recOfList live es).ok = okFrom live ⟨0, 0⟩ es := by
  cases live with
  | false => simp [recOfList, Rec.ok, okFrom_okDead]
  | true =>
    cases es with
    | nil => simp [recOfList, Rec.ok, okFrom, okDead]
    | cons e es => simp [recOfList, Rec.ok, okFrom, okFrom_okDead]

/-- The entry loop of `sync_scan_deltas`: when it ends with `ok` and a
position that is not zero, it has read every entry of the record and
checked them. -/
theorem scan_loop2 (src : Array UInt8) (actors : UInt32) (live : Bool) (items : UInt64) (fuel : Nat) :
    ∀ (at_ : UInt32) (ok ranged : Bool) (below : Dotted) (j : UInt64) (at' : UInt32) (ranged' : Bool)
      (below' : Dotted) (j' : UInt64), j.toNat ≤ items.toNat →
    sync_scan_deltas.loop2 src actors at_ ok ranged live items below j fuel =
      some (at', true, ranged', below', j') → at' ≠ 0 →
    ok = true ∧ at' = posAfter src at_ (items.toNat - j.toNat) ∧
      okFrom (live && j == 0) below (entriesAt src at_ (items.toNat - j.toNat)) = true := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ h; simp [sync_scan_deltas.loop2] at h
  | succ fuel ih =>
    intro at_ ok ranged below j at' ranged' below' j' hj h hat
    unfold sync_scan_deltas.loop2 at h
    by_cases hc : ((ok && (at_ != 0)) && decide (j < items)) = true
    · simp only [hc, ↓reduceIte, Option.bind_eq_bind] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨hok, _⟩, hlt⟩ := hc
      rw [UInt64.lt_iff_toNat_lt] at hlt
      have hilt := items.toNat_lt
      have hj1 := toNat_succ64 j (by omega)
      rcases Option.bind_eq_some_iff.mp h with ⟨it, hit, h⟩
      have := sync_item_some _ _ _ _ hit
      subst this
      obtain ⟨d, hd⟩ : ∃ d, items.toNat - j.toNat = d + 1 := ⟨items.toNat - j.toNat - 1, by omega⟩
      have hd' : items.toNat - (j + 1).toNat = d := by omega
      have hj0 : ((j + 1) == 0) = false := by
        rw [beq_eq_false_iff_ne]; intro he
        have := congrArg UInt64.toNat he
        have h0 : (0 : UInt64).toNat = 0 := rfl
        rw [hj1, h0] at this; omega
      rw [hd, entriesAt_succ, posAfter_succ]
      by_cases hok2 : (((((itemAt src at_).next != 0) && decide ((itemAt src at_).actor < DOT_ACTOR_LIMIT.toUInt64)) &&
          ((itemAt src at_).seq != 0)) && decide ((itemAt src at_).seq ≤ DOT_SEQ_MAX)) = true
      · simp only [hok2, ↓reduceIte, sync_entry_eq, dotted_less_eq, Option.bind_some, Option.pure_def] at h
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hok2
        obtain ⟨⟨_, hsn⟩, hsm⟩ := hok2
        have hds : (dseq (entryOf (itemAt src at_)).dot != 0) = true := by
          rw [dseq_entryOf _ hsm]; exact bne_iff_ne.mpr hsn
        generalize (live && j == 0) = g at h ⊢
        cases g with
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.bind_some] at h
          obtain ⟨_, h2, h3⟩ := ih _ _ _ _ _ _ _ _ _ (by omega) h hat
          rw [hd', hj0, Bool.and_false] at h3
          rw [hd'] at h2
          refine ⟨hok, h2, ?_⟩
          simp only [okFrom, hds, h3, Bool.and_self]
        | false =>
          simp only [Bool.not_false, ↓reduceIte, Option.bind_some] at h
          obtain ⟨h1, h2, h3⟩ := ih _ _ _ _ _ _ _ _ _ (by omega) h hat
          rw [hd', hj0, Bool.and_false] at h3
          rw [hd'] at h2
          refine ⟨hok, h2, ?_⟩
          simp only [okFrom, hds, h1, h3, Bool.and_self]
      · have hok2' := eq_false_of_ne_true hok2
        simp only [hok2', Bool.false_eq_true, ↓reduceIte, Option.bind_some, Option.pure_def] at h
        obtain ⟨h1, _, _⟩ := ih _ _ _ _ _ _ _ _ _ (by omega) h hat
        exact absurd h1 (by simp)
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, _, _, _⟩ := h
      simp only [Bool.true_and, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, not_and] at hc
      have hge : ¬ j < items := hc hat
      rw [UInt64.lt_iff_toNat_lt] at hge
      have hz : items.toNat - j.toNat = 0 := by omega
      rw [hz]
      exact ⟨rfl, rfl, rfl⟩

/-- `n` records from `at_` on, one after the other, each holding an entry
and one `sync_delta_ok` accepts. -/
def WF (src : Array UInt8) : UInt32 → Nat → Prop
  | _, 0 => True
  | at_, n + 1 => 0 < (recAt src at_).size ∧ (recAt src at_).ok = true ∧ WF src (recEnd src at_) n

theorem WF_succ (src : Array UInt8) (at_ : UInt32) (n : Nat) :
    WF src at_ (n + 1) ↔ 0 < (recAt src at_).size ∧ (recAt src at_).ok = true ∧ WF src (recEnd src at_) n :=
  Iff.rfl

/-- The record loop of `sync_scan_deltas`: when it ends with `ok`, a
position that is not zero and every record counted, the records it walked
are well formed. -/
theorem scan_loop1 (src : Array UInt8) (lo hi : UInt64) (actors : UInt32) (fuel : Nat) :
    ∀ (at_ : UInt32) (ok ranged : Bool) (n : UInt64) (at' : UInt32) (ranged' : Bool) (n' : UInt64),
    n.toNat ≤ (hi - lo).toNat →
    sync_scan_deltas.loop1 src lo hi actors at_ ok ranged n fuel = some (at', true, ranged', n') →
    at' ≠ 0 → n' = hi - lo →
    WF src at_ ((hi - lo).toNat - n.toNat) ∧ ok = true ∧ at_ ≠ 0 := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ h; simp [sync_scan_deltas.loop1] at h
  | succ fuel ih =>
    intro at_ ok ranged n at' ranged' n' hn h hat hn'
    unfold sync_scan_deltas.loop1 at h
    by_cases hc : ((ok && (at_ != 0)) && decide (n < hi - lo)) = true
    · simp only [hc, ↓reduceIte, Option.bind_eq_bind] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hc
      obtain ⟨⟨hok, hat0⟩, hlt⟩ := hc
      rw [UInt64.lt_iff_toNat_lt] at hlt
      have hilt := (hi - lo).toNat_lt
      have hn1 := toNat_succ64 n (by omega)
      rcases Option.bind_eq_some_iff.mp h with ⟨hd, hhd, h⟩
      have := enc_get_some _ _ _ _ hhd
      subst this
      rcases Option.bind_eq_some_iff.mp h with ⟨⟨at2, ok2, rg2, b2, j2⟩, hl2, h⟩
      simp only at h
      obtain ⟨hwf, hok2, hat2⟩ := ih at2 ok2 rg2 (n + 1) at' ranged' n' (by omega) h hat hn'
      subst hok2
      obtain ⟨hv, hpos, hokf⟩ := scan_loop2 src actors _ _ fuel _ _ _ _ 0 at2 rg2 b2 j2 (Nat.zero_le _) hl2 hat2
      have h00 : (0 : UInt64).toNat = 0 := rfl
      simp only [h00, Nat.sub_zero, beq_self_eq_true, Bool.and_true] at hpos hokf
      obtain ⟨d, hd⟩ : ∃ d, (hi - lo).toNat - n.toNat = d + 1 := ⟨(hi - lo).toNat - n.toNat - 1, by omega⟩
      have hd' : (hi - lo).toNat - (n + 1).toNat = d := by omega
      rw [hd'] at hwf
      rw [hd, WF_succ]
      refine ⟨⟨?_, ?_, ?_⟩, hok, hat0⟩
      · rw [recAt_size, itemsOf_eq]
        have hne : (getV src at_).value.toNat ≠ 0 := by
          intro hz
          have : (getV src at_).value = 0 := UInt64.toNat.inj hz
          rw [this] at hv; simp at hv
        omega
      · unfold recAt
        rw [ok_recOfList]
        exact hokf
      · have : recEnd src at_ = at2 := hpos.symm
        rw [this]; exact hwf
    · have hc' := eq_false_of_ne_true hc
      simp only [hc', Bool.false_eq_true, ↓reduceIte, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, _, rfl⟩ := h
      have hz : (hi - lo).toNat - n.toNat = 0 := by rw [hn']; omega
      rw [hz]
      exact ⟨trivial, rfl, hat⟩

theorem scan_deltas_wf (src : Array UInt8) (start : UInt32) (lo hi : UInt64) (actors : UInt32) (fuel : Nat)
    (head : SyncHead) (h : sync_scan_deltas src start lo hi actors fuel = some (.Ok head)) :
    head.lo = lo ∧ head.hi = hi ∧ head.at_ = start ∧ lo < hi ∧ hi ≤ SYNC_SEQ_MAX ∧
      WF src start (hi.toNat - lo.toNat) := by
  unfold sync_scan_deltas at h
  simp only [Option.bind_eq_bind] at h
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨at', ok', rg', n'⟩, hl, h⟩
  simp only [Option.pure_def, Option.some.injEq] at h
  by_cases hc : (((ok' && (at' != 0)) && (at' == src.size.toUInt32)) && (n' == hi - lo)) = true
  · simp only [hc, ↓reduceIte] at h
    simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hc
    obtain ⟨⟨⟨hok, hat⟩, _⟩, hn'⟩ := hc
    subst hok
    obtain ⟨hwf, hok0, _⟩ := scan_loop1 src lo hi actors fuel start _ true 0 at' rg' n' (Nat.zero_le _) hl hat hn'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok0
    have hsub : (hi - lo).toNat = hi.toNat - lo.toNat :=
      UInt64.toNat_sub_of_le _ _ (by have := hok0.1; rw [UInt64.lt_iff_toNat_lt] at this; rw [UInt64.le_iff_toNat_le]; omega)
    have h00 : (0 : UInt64).toNat = 0 := rfl
    rw [h00, Nat.sub_zero, hsub] at hwf
    cases rg' with
    | false => simp at h
    | true =>
      simp only [↓reduceIte, Result_SyncHead_Error.Ok.injEq] at h
      rw [← h]
      exact ⟨rfl, rfl, rfl, hok0.1, hok0.2, hwf⟩
  · have hc' := eq_false_of_ne_true hc
    simp [hc'] at h

/-- **What `sync_scan` checked.** An accepted message is a state message,
or a deltas message whose interval is not empty and ends within `2^63 - 1`
and which holds, from the position the header gives, `hi - lo` records, each
with an entry and one `sync_delta_ok` accepts. -/
theorem scan_cases (src : Array UInt8) (actors : UInt32) (fuel : Nat) (head : SyncHead)
    (h : sync_scan src actors fuel = some (.Ok head)) :
    head.kind = ENC_SYNC_STATE ∨ (head.kind = ENC_SYNC_DELTAS ∧ head.lo < head.hi ∧ head.hi ≤ SYNC_SEQ_MAX ∧
      WF src head.at_ (head.hi.toNat - head.lo.toNat)) := by
  unfold sync_scan at h
  simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_some] at h
  split at h
  · simp at h
  · split at h
    · rcases Option.bind_eq_some_iff.mp h with ⟨lo, _, h⟩
      rcases Option.bind_eq_some_iff.mp h with ⟨hi, _, h⟩
      split at h
      · cases h
      · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := scan_deltas_wf _ _ _ _ _ _ _ h
        have hkind : head.kind = ENC_SYNC_DELTAS := by
          unfold sync_scan_deltas at h
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
          obtain ⟨_, _, h⟩ := h
          split at h
          · split at h
            · simp only [Result_SyncHead_Error.Ok.injEq] at h
              rw [← h]
            · cases h
          · cases h
        rw [h1, h2, h3]
        exact Or.inr ⟨hkind, h4, h5, h6⟩
    · rcases Option.bind_eq_some_iff.mp h with ⟨r7, _, h⟩
      split at h
      · simp at h
      · rcases Option.bind_eq_some_iff.mp h with ⟨r9, _, h⟩
        simp only [Option.some.injEq] at h
        cases r9 with
        | Err e => simp at h
        | Ok st =>
          simp only at h
          split at h
          · simp at h
          · simp only [Result_SyncHead_Error.Ok.injEq] at h
            rw [← h]
            exact Or.inl rfl

/-! ## Walking a scanned message -/

theorem skip_loop (src : Array UInt8) (items : UInt64) (fuel : Nat) :
    ∀ (at_ : UInt32) (j : UInt64) (at' : UInt32) (j' : UInt64), j.toNat ≤ items.toNat →
    sync_skip.loop1 src at_ items j fuel = some (at', j') →
    at' = posAfter src at_ (items.toNat - j.toNat) := by
  induction fuel with
  | zero => intro _ _ _ _ _ h; simp [sync_skip.loop1] at h
  | succ fuel ih =>
    intro at_ j at' j' hj h
    unfold sync_skip.loop1 at h
    by_cases hlt : j.toNat < items.toNat
    · have hcd : decide (j < items) = true := decide_eq_true (UInt64.lt_iff_toNat_lt.mpr hlt)
      have hilt := items.toNat_lt
      have hj1 := toNat_succ64 j (by omega)
      simp only [hcd, ↓reduceIte, Option.bind_eq_bind] at h
      rcases Option.bind_eq_some_iff.mp h with ⟨it, hit, h⟩
      have := sync_item_some _ _ _ _ hit
      subst this
      have := ih _ _ _ _ (by omega) h
      obtain ⟨d, hd⟩ : ∃ d, items.toNat - j.toNat = d + 1 := ⟨items.toNat - j.toNat - 1, by omega⟩
      have hd' : items.toNat - (j + 1).toNat = d := by omega
      rw [hd, posAfter_succ, this, hd']
    · have hcd : decide (j < items) = false :=
        decide_eq_false (fun hh => hlt (UInt64.lt_iff_toNat_lt.mp hh))
      simp only [hcd, Bool.false_eq_true, ↓reduceIte, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      have hz : items.toNat - j.toNat = 0 := by omega
      rw [hz, ← h.1]; rfl

/-- `sync_skip` returns the position after the record. -/
theorem sync_skip_some (src : Array UInt8) (start : UInt32) (fuel : Nat) (p : UInt32)
    (h : sync_skip src start fuel = some p) : p = recEnd src start := by
  unfold sync_skip at h
  simp only [Option.bind_eq_bind] at h
  rcases Option.bind_eq_some_iff.mp h with ⟨hd, hhd, h⟩
  have := enc_get_some _ _ _ _ hhd
  subst this
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨at', j'⟩, hl, h⟩
  simp only [Option.pure_def, Option.some.injEq] at h
  rw [← h]
  have := skip_loop src _ fuel _ 0 at' j' (Nat.zero_le _) hl
  rw [this]; rfl

theorem apply_loop_next (src : Array UInt8) (removed : UInt64) (fuel : Nat) :
    ∀ (entries : Array Dotted) (at_ count : UInt32) (changed : Bool) (j : UInt64)
      (res : Array Dotted × UInt32 × UInt32 × Bool × UInt64), j.toNat ≤ removed.toNat →
    sync_apply.loop1 entries src at_ count changed removed j fuel = some res →
    res.2.1 = posAfter src at_ (removed.toNat - j.toNat) := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ h; simp [sync_apply.loop1] at h
  | succ fuel ih =>
    intro entries at_ count changed j res hj h
    unfold sync_apply.loop1 at h
    by_cases hlt : j.toNat < removed.toNat
    · have hcd : decide (j < removed) = true := decide_eq_true (UInt64.lt_iff_toNat_lt.mpr hlt)
      have hilt := removed.toNat_lt
      have hj1 := toNat_succ64 j (by omega)
      simp only [hcd, ↓reduceIte, Option.bind_eq_bind] at h
      rcases Option.bind_eq_some_iff.mp h with ⟨it, hit, h⟩
      have := sync_item_some _ _ _ _ hit
      subst this
      simp only [sync_entry_eq, Option.bind_some] at h
      rcases Option.bind_eq_some_iff.mp h with ⟨⟨r5, e1⟩, _, h⟩
      rcases Option.bind_eq_some_iff.mp h with ⟨⟨e2, c2, ch2⟩, _, h⟩
      have := ih _ _ _ _ _ _ (by omega) h
      obtain ⟨d, hd⟩ : ∃ d, removed.toNat - j.toNat = d + 1 := ⟨removed.toNat - j.toNat - 1, by omega⟩
      have hd' : removed.toNat - (j + 1).toNat = d := by omega
      rw [hd, posAfter_succ, this, hd']
    · have hcd : decide (j < removed) = false :=
        decide_eq_false (fun hh => hlt (UInt64.lt_iff_toNat_lt.mp hh))
      simp only [hcd, Bool.false_eq_true, ↓reduceIte, Option.pure_def, Option.some.injEq] at h
      have hz : removed.toNat - j.toNat = 0 := by omega
      rw [hz, ← h]; rfl

/-- **`sync_apply` ends where the record ends**: the position it returns is
the one `sync_skip` returns, whatever it stores. -/
theorem sync_apply_next (entries : Array Dotted) (size : UInt32) (vv : Array UInt64) (src : Array UInt8)
    (start : UInt32) (fuel : Nat) (step : SyncStep) (e' : Array Dotted) (v' : Array UInt64)
    (h : sync_apply entries size vv src start fuel = some (step, e', v')) : step.next = recEnd src start := by
  unfold sync_apply at h
  simp only [Option.bind_eq_bind] at h
  rcases Option.bind_eq_some_iff.mp h with ⟨hd, hhd, h⟩
  have := enc_get_some _ _ _ _ hhd
  subst this
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨at1, live⟩, hlive, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨e1, at2, c1, ch1, j1⟩, hloop, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨e2, v2, c2, ch2⟩, _, h⟩
  simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  rw [← h.1]
  show at2 = _
  have hat2 := apply_loop_next src _ fuel _ _ _ _ 0 _ (Nat.zero_le _) hloop
  have h00 : (0 : UInt64).toNat = 0 := rfl
  simp only [h00, Nat.sub_zero] at hat2
  rw [hat2]
  have hsh : ((getV src start).value >>> (1 : UInt64)).toNat = (getV src start).value.toNat / 2 := by
    rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; rfl
  unfold recEnd
  rw [hsh, itemsOf_eq]
  by_cases hl : (((getV src start).value &&& (1 : UInt64)) == (1 : UInt64)) = true
  · simp only [hl, ↓reduceIte, Option.bind_eq_bind] at hlive
    rcases Option.bind_eq_some_iff.mp hlive with ⟨it, hit, hlive⟩
    have := sync_item_some _ _ _ _ hit
    subst this
    simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hlive
    rw [(live_iff _).mp hl, posAfter_succ, ← hlive.1]
  · have hl' := eq_false_of_ne_true hl
    simp only [hl', Bool.false_eq_true, ↓reduceIte, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hlive
    have : (getV src start).value.toNat % 2 = 0 := by
      have h2 : ¬ (getV src start).value.toNat % 2 = 1 := fun hh => hl ((live_iff (getV src start).value).mpr hh)
      omega
    rw [this, Nat.add_zero, ← hlive.1]

theorem receive_loop1_wf (seen : UInt64) (src : Array UInt8) (fuel : Nat) :
    ∀ (at_ : UInt32) (seq : UInt64) (at' : UInt32) (seq' : UInt64) (n : Nat), seq ≤ seen →
    seen.toNat - seq.toNat ≤ n → WF src at_ n →
    sync_receive_deltas.loop1 seen src at_ seq fuel = some (at', seq') →
    WF src at' (n - (seen.toNat - seq.toNat)) := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ h; simp [sync_receive_deltas.loop1] at h
  | succ fuel ih =>
    intro at_ seq at' seq' n hle hn hwf h
    unfold sync_receive_deltas.loop1 at h
    rw [UInt64.le_iff_toNat_le] at hle
    by_cases hlt : seq < seen
    · simp only [hlt, decide_true, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨r1, hr1, h⟩ := h
      have := sync_skip_some _ _ _ _ hr1
      subst this
      rw [UInt64.lt_iff_toNat_lt] at hlt
      have hslt := seen.toNat_lt
      have hs1 := toNat_succ64 seq (by omega)
      obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
      have := ih _ _ _ _ d (by rw [UInt64.le_iff_toNat_le]; omega) (by omega) ((WF_succ _ _ _).mp hwf).2.2 h
      have he : d + 1 - (seen.toNat - seq.toNat) = d - (seen.toNat - (seq + 1).toNat) := by omega
      rw [he]; exact this
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, Option.pure_def, Option.some.injEq,
        Prod.mk.injEq] at h
      rw [UInt64.lt_iff_toNat_lt] at hlt
      have hz : seen.toNat - seq.toNat = 0 := by omega
      rw [hz, ← h.1]; exact hwf

/-- **The apply loop of `sync_receive_deltas` keeps the invariant of the
log.** From a log with the invariant, at a position where the records up to
`head.hi` are well formed, with sequence numbers left for all of them: the
log it returns has the invariant, over storage of the same size, and its
`next` moved by at most the number of records applied. -/
theorem receive_loop2_refines (src : Array UInt8) (head : SyncHead) (fuel : Nat) :
    ∀ (entries : Array Dotted) (vv : Array UInt64) (slots : Array SyncSlot) (at_ : UInt32) (seq : UInt64)
      (count : UInt32) (grown : SyncLog) (more : Bool) (res : Array Dotted × Array UInt64 × Array SyncSlot ×
        UInt32 × UInt64 × UInt32 × SyncLog × Bool) (m : Model),
    Refines slots grown m → seq ≤ head.hi → WF src at_ (head.hi.toNat - seq.toNat) →
    m.next + (head.hi.toNat - seq.toNat) ≤ 2 ^ 63 - 1 →
    (more = true → slots.size + (head.hi.toNat - seq.toNat) + 14 ≤ fuel) →
    sync_receive_deltas.loop2 entries vv slots src head at_ seq count grown more fuel = some res →
    ∃ m', Refines res.2.2.1 res.2.2.2.2.2.2.1 m' ∧ res.2.2.1.size = slots.size ∧ m.next ≤ m'.next ∧
      m'.next + (head.hi.toNat - res.2.2.2.2.1.toNat) ≤ m.next + (head.hi.toNat - seq.toNat) := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h; simp [sync_receive_deltas.loop2] at h
  | succ fuel ih =>
    intro entries vv slots at_ seq count grown more res m href hle hwf hbound hfuel h
    unfold sync_receive_deltas.loop2 at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨hmore, hlt⟩ := hc
      rw [UInt64.lt_iff_toNat_lt] at hlt
      have hhlt := head.hi.toNat_lt
      have hs1 := toNat_succ64 seq (by omega)
      have hf := hfuel hmore
      obtain ⟨d, hd⟩ : ∃ d, head.hi.toNat - seq.toNat = d + 1 := ⟨head.hi.toNat - seq.toNat - 1, by omega⟩
      have hd' : head.hi.toNat - (seq + 1).toNat = d := by omega
      rw [hd] at hwf hbound hf
      obtain ⟨hw0, hwok, hwrest⟩ := (WF_succ _ _ _).mp hwf
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨r4, e1, v1⟩, _, ⟨e2, v2, s2, at2, seq2, c2, g2, m2⟩, hstep, hrec⟩ := h
      cases r4 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hstep
        obtain ⟨_, _, rfl, rfl, rfl, _, rfl, rfl⟩ := hstep
        exact ih _ _ _ _ _ _ _ _ res m href hle (by rw [hd]; exact hwf) (by rw [hd]; exact hbound)
          (by intro hh; cases hh) hrec
      | true =>
        simp only [↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff] at hstep
        obtain ⟨⟨step, e3, v3⟩, happ, ⟨s3, g3⟩, hrl, hfin⟩ := hstep
        simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hfin
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hfin
        have hnext := sync_apply_next _ _ _ _ _ _ _ _ _ happ
        have hle1 : seq + 1 ≤ head.hi := by rw [UInt64.le_iff_toNat_le]; omega
        by_cases hch : step.changed = true
        · simp only [hch, ↓reduceIte, Option.bind_eq_bind] at hrl
          obtain ⟨k, log', out, hrelog, hrefk, _, hszk, _, _⟩ := sync_relog_ok href src at_ hw0 hwok (by omega)
            fuel (by omega)
          rw [hrelog] at hrl
          simp only [Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hrl
          obtain ⟨rfl, rfl⟩ := hrl
          have hmn : ((m.record (recAt src at_)).trim k).next = m.next + 1 := rfl
          obtain ⟨m', h1, h2, h3, h4⟩ := ih _ _ _ _ _ _ _ _ res _ hrefk hle1
            (by rw [hd']; show WF src step.next d; rw [hnext]; exact hwrest) (by rw [hd', hmn]; omega)
            (fun _ => by rw [hszk, hd']; omega) hrec
          rw [hmn, hd'] at h4
          rw [hmn] at h3
          exact ⟨m', h1, by rw [h2, hszk], by omega, by rw [hd]; omega⟩
        · have hch' := eq_false_of_ne_true hch
          simp only [hch', Bool.false_eq_true, ↓reduceIte, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hrl
          obtain ⟨rfl, rfl⟩ := hrl
          obtain ⟨m', h1, h2, h3, h4⟩ := ih _ _ _ _ _ _ _ _ res _ href hle1
            (by rw [hd']; show WF src step.next d; rw [hnext]; exact hwrest) (by rw [hd']; omega)
            (fun _ => by rw [hd']; omega) hrec
          rw [hd'] at h4
          exact ⟨m', h1, h2, h3, by rw [hd]; omega⟩
    · simp only [Option.pure_def, Option.some.injEq] at h
      subst h
      exact ⟨m, href, rfl, Nat.le_refl _, Nat.le_refl _⟩

theorem receive_deltas_refines {m : Model} (entries : Array Dotted) (size : UInt32) (vv : Array UInt64)
    (slots : Array SyncSlot) (log : SyncLog) (seen : UInt64) (src : Array UInt8) (head : SyncHead) (fuel : Nat)
    (r : Result_SyncReceipt_Error) (out : Array Dotted) (out_vv : Array UInt64) (out_slots : Array SyncSlot)
    (href : Refines slots log m) (hlo : head.lo ≤ seen) (hhi : seen < head.hi)
    (hwf : WF src head.at_ (head.hi.toNat - head.lo.toNat))
    (hbound : m.next + (head.hi.toNat - seen.toNat) ≤ 2 ^ 63 - 1)
    (hf : slots.size + (head.hi.toNat - seen.toNat) + 14 ≤ fuel)
    (h : sync_receive_deltas entries size vv slots log seen src head fuel = some (r, out, out_vv, out_slots)) :
    (∀ rc, r = .Ok rc → ∃ m', Refines out_slots rc.log m' ∧ out_slots.size = slots.size ∧ m.next ≤ m'.next ∧
        m'.next + (head.hi.toNat - rc.seen.toNat) ≤ m.next + (head.hi.toNat - seen.toNat)) ∧
    (∀ e, r = .Err e → out_slots = slots) := by
  unfold sync_receive_deltas at h
  simp only [Option.bind_eq_bind] at h
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨p1, p2⟩, hp, h2⟩
  have hseq := receive_loop1 seen src fuel head.at_ head.lo p1 p2 hlo hp
  subst hseq
  rw [UInt64.le_iff_toNat_le] at hlo
  rw [UInt64.lt_iff_toNat_lt] at hhi
  have hwf' := receive_loop1_wf p2 src fuel head.at_ head.lo p1 p2 _ (by rw [UInt64.le_iff_toNat_le]; omega)
    (by omega) hwf hp
  have he : head.hi.toNat - head.lo.toNat - (p2.toNat - head.lo.toNat) = head.hi.toNat - p2.toNat := by omega
  rw [he] at hwf'
  rcases Option.bind_eq_some_iff.mp h2 with ⟨⟨fits, mid, mid_vv⟩, hfit, h3⟩
  cases fits with
  | false =>
    simp only [Bool.not_false, ↓reduceIte, Option.pure_def, Option.bind_some, Option.some.injEq,
      Prod.mk.injEq] at h3
    obtain ⟨rfl, _, _, rfl⟩ := h3
    exact ⟨fun rc hrc => (by cases hrc), fun _ _ => rfl⟩
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind] at h3
    rcases Option.bind_eq_some_iff.mp h3 with ⟨y, hy, h4⟩
    rcases Option.bind_eq_some_iff.mp hy with ⟨res, hloop, h5⟩
    simp only [Option.pure_def, Option.some.injEq] at h4 h5
    subst h5
    simp only [Prod.mk.injEq] at h4
    obtain ⟨rfl, _, _, rfl⟩ := h4
    refine ⟨fun rc hrc => ?_, fun e he => (by cases he)⟩
    simp only [Result_SyncReceipt_Error.Ok.injEq] at hrc
    subst hrc
    exact receive_loop2_refines src head fuel _ _ _ _ _ _ _ _ res m href
      (by rw [UInt64.le_iff_toNat_le]; omega) hwf' hbound (fun _ => hf) hloop

/-! ## Every outcome of `sync_receive_changes` -/

section Outcome

variable (entries : Array Dotted) (count : UInt32) (vv : Array UInt64) (slots : Array SyncSlot)
  (log : SyncLog) (seen : UInt64) (src : Array UInt8) (scratch : Array Dotted) (scratch_vv : Array UInt64)
  (fuel : Nat) (r : Result_SyncReceipt_Error) (out : Array Dotted) (out_vv : Array UInt64)
  (out_slots : Array SyncSlot) (out_scratch : Array Dotted) (out_scratch_vv : Array UInt64)

/-- **Every outcome of `sync_receive_changes` keeps the invariant of the log.** On
a log with the invariant, whatever `sync_receive_changes` returns — a refusal, a
duplicate, an applied full state, applied deltas, or an error — the slot
storage keeps its size; an error leaves the slots as they were, so the log
the caller still holds has the invariant; and a receipt's log has the
invariant over the returned slots, for a model whose `next` moved forward
by at most the number of the sender's changes applied (`seen' - seen`).
The fuel covers the storage and the records of a deltas message;
`sync_receive_keeps` gives a bound that does not mention the message. -/
theorem sync_receive_refines {m : Model} (hm : Refines slots log m)
    (hf : ∀ head, sync_scan src vv.size.toUInt32 fuel = some (.Ok head) → head.kind = ENC_SYNC_DELTAS →
      slots.size + (head.hi.toNat - seen.toNat) + 14 ≤ fuel)
    (h : sync_receive_changes entries count vv slots log seen src scratch scratch_vv fuel =
      some (r, out, out_vv, out_slots, out_scratch, out_scratch_vv)) :
    out_slots.size = slots.size ∧ (∀ e, r = .Err e → out_slots = slots) ∧
      ∀ rc, r = .Ok rc → ∃ m', Refines out_slots rc.log m' ∧ m.next ≤ m'.next ∧
        m'.next ≤ m.next + (rc.seen.toNat - seen.toNat) := by
  have same : ∀ rc, r = .Ok rc → rc.log = log → rc.seen = seen → out_slots = slots →
      ∃ m', Refines out_slots rc.log m' ∧ m.next ≤ m'.next ∧ m'.next ≤ m.next + (rc.seen.toNat - seen.toNat) :=
    fun rc _ h1 h2 h3 => ⟨m, by rw [h1, h3]; exact hm, Nat.le_refl _, by omega⟩
  unfold sync_receive_changes at h
  cases hs : sync_scan src vv.size.toUInt32 fuel with
  | none => simp [hs] at h
  | some sc =>
    cases sc with
    | Err e =>
      simp only [hs, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq,
        Prod.mk.injEq] at h
      obtain ⟨rfl, _, _, rfl, _⟩ := h
      exact ⟨rfl, fun _ _ => rfl, fun rc hrc => (by cases hrc)⟩
    | Ok head =>
      simp only [Option.bind_eq_bind, hs, Option.bind_some] at h
      split at h
      · simp only [Option.pure_def, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, _, _, rfl, _⟩ := h
        exact ⟨rfl, fun _ _ => rfl, fun rc hrc => (by cases hrc)⟩
      · split at h
        · simp only [Option.pure_def, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, _, _, rfl, _⟩ := h
          refine ⟨rfl, fun e he => (by cases he), fun rc hrc => ?_⟩
          simp only [Result_SyncReceipt_Error.Ok.injEq] at hrc
          subst hrc
          exact same _ rfl rfl rfl rfl
        · rename_i hlo
          have hlo' : head.lo ≤ seen := by
            have : ¬ seen < head.lo := by simpa using hlo
            rw [UInt64.lt_iff_toNat_lt] at this
            rw [UInt64.le_iff_toNat_le]; omega
          split at h
          · simp only [Option.pure_def, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, _, _, rfl, _⟩ := h
            refine ⟨rfl, fun e he => (by cases he), fun rc hrc => ?_⟩
            simp only [Result_SyncReceipt_Error.Ok.injEq] at hrc
            subst hrc
            exact same _ rfl rfl rfl rfl
          · rename_i hhi
            have hhi' : seen.toNat < head.hi.toNat := by
              have : ¬ head.hi ≤ seen := by simpa using hhi
              rw [UInt64.le_iff_toNat_le] at this; omega
            split at h
            · simp only [Option.pure_def, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, _, _, rfl, _⟩ := h
              exact ⟨rfl, fun _ _ => rfl, fun rc hrc => (by cases hrc)⟩
            · rename_i hov
              simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, not_or, not_and] at hov
              have hnext : m.next < 2 ^ 63 - 1 := by
                have h1 := hov.1
                have : ¬ (2 ^ 63 - 1 ≤ log.next.toNat) := fun hh => h1 (by
                  show SYNC_SEQ_MAX ≤ log.next
                  rw [UInt64.le_iff_toNat_le]; exact hh)
                rw [hm.next] at this
                omega
              split at h
              · cases hst : sync_receive_state entries count vv log src head scratch scratch_vv fuel with
                | none => simp [hst] at h
                | some p =>
                  obtain ⟨r', o, ov, os, osv⟩ := p
                  simp only [hst, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, _, _, rfl, _⟩ := h
                  refine ⟨rfl, fun _ _ => rfl, fun rc hrc => ?_⟩
                  subst hrc
                  obtain ⟨hseen, hl⟩ := receive_state_ok entries count vv log src head scratch scratch_vv fuel
                    rc o ov os osv hst
                  rcases hl with hl | hl
                  · exact ⟨m, by rw [hl]; exact hm, Nat.le_refl _, by omega⟩
                  · have hn1 : (log.next + 1).toNat = m.next + 1 := by
                      rw [toNat_succ64 log.next (by rw [hm.next]; omega), hm.next]
                    refine ⟨Model.start (m.next + 1), ?_, by show m.next ≤ m.next + 1; omega, ?_⟩
                    · rw [hl]
                      exact ⟨hm.size, Nat.zero_le _, hn1, hn1, rfl, by show m.next + 1 ≤ _; omega,
                        fun _ hr => by simp [Model.start] at hr, fun _ hr => by simp [Model.start] at hr, rfl⟩
                    · show m.next + 1 ≤ _
                      rw [hseen]; omega
              · rename_i hne
                have hkind : head.kind = ENC_SYNC_DELTAS := by
                  rcases scan_cases _ _ _ _ hs with hk | hk
                  · rw [hk] at hne; simp at hne
                  · exact hk.1
                have hf' := hf head hs hkind
                obtain ⟨_, _, _, hwf⟩ := (scan_cases _ _ _ _ hs).resolve_left (by
                  rw [hkind]; decide)
                have hsub : (head.hi - seen).toNat = head.hi.toNat - seen.toNat :=
                  UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; omega)
                have hbound : m.next + (head.hi.toNat - seen.toNat) ≤ 2 ^ 63 - 1 := by
                  have h2 := hov.2 (by rw [hkind]; rfl)
                  have h3 : ¬ (SYNC_SEQ_MAX - log.next).toNat < (head.hi - seen).toNat := fun hh =>
                    h2 (UInt64.lt_iff_toNat_lt.mpr hh)
                  rw [hsub, UInt64.toNat_sub_of_le _ _ (by
                    rw [UInt64.le_iff_toNat_le, hm.next]; show m.next ≤ 2 ^ 63 - 1; omega), hm.next] at h3
                  have : SYNC_SEQ_MAX.toNat = 2 ^ 63 - 1 := rfl
                  omega
                cases hst : sync_receive_deltas entries count vv slots log seen src head fuel with
                | none => simp [hst] at h
                | some p =>
                  obtain ⟨r', o, ov, os⟩ := p
                  simp only [hst, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, _, _, rfl, _⟩ := h
                  obtain ⟨hok, herr⟩ := receive_deltas_refines entries count vv slots log seen src head fuel r' o ov
                    os hm hlo' (UInt64.lt_iff_toNat_lt.mpr hhi') hwf hbound hf' hst
                  refine ⟨?_, herr, fun rc hrc => ?_⟩
                  · cases r' with
                    | Ok rc => exact (hok rc rfl).choose_spec.2.1
                    | Err e => rw [herr e rfl]
                  · subst hrc
                    obtain ⟨m', h1, _, h3, h4⟩ := hok rc rfl
                    have hs2 := receive_deltas_seen entries count vv slots log seen src head fuel rc o ov os hlo'
                      (by rw [UInt64.le_iff_toNat_le]; omega) hst
                    rw [UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le] at hs2
                    exact ⟨m', h1, h3, by omega⟩

/-- **Every outcome of `sync_receive_changes` keeps the invariant of the log**, for
every fuel from `len(slots) + 2^63 + 14` on: an accepted interval ends
within `2^63 - 1`, so that covers every message. -/
theorem sync_receive_keeps {m : Model} (hm : Refines slots log m) (hf : slots.size + 2 ^ 63 + 14 ≤ fuel)
    (h : sync_receive_changes entries count vv slots log seen src scratch scratch_vv fuel =
      some (r, out, out_vv, out_slots, out_scratch, out_scratch_vv)) :
    out_slots.size = slots.size ∧ (∀ e, r = .Err e → out_slots = slots) ∧
      ∀ rc, r = .Ok rc → ∃ m', Refines out_slots rc.log m' ∧ m.next ≤ m'.next ∧
        m'.next ≤ m.next + (rc.seen.toNat - seen.toNat) := by
  refine sync_receive_refines entries count vv slots log seen src scratch scratch_vv fuel r out out_vv out_slots
    out_scratch out_scratch_vv hm (fun head hs hk => ?_) h
  have hhi := ((scan_cases _ _ _ _ hs).resolve_left (by rw [hk]; decide)).2.2.1
  rw [UInt64.le_iff_toNat_le] at hhi
  have : SYNC_SEQ_MAX.toNat = 2 ^ 63 - 1 := rfl
  omega

end Outcome

end Oak.Stdlib.Crdt.SyncRefinement
