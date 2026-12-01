import Oak.Stdlib.CrdtSyncDeltasRefinement

/-!
# Oak.Stdlib.CrdtSyncCanonRefinement — an accepted deltas message is canonical

Over the extracted `sync_scan` of `stdlib/crdt_sync.oak`, backward: what
acceptance says about the bytes.

* `getV_canon`, `item_canon`: a read that succeeds consumed the canonical
  bytes of what it returns (`enc_get_canonical`), and an item whose actor
  is below `DOT_ACTOR_LIMIT` and whose sequence number is within
  `DOT_SEQ_MAX` — the two bounds `sync_scan_deltas` checks — is the
  encoding of the entry it denotes.
* `sync_scan_canonical`: **a deltas message `sync_scan` accepts is, byte
  for byte, `msgOf lo hi rs`** for the records `rs` it reads as
  (`recsAt`), each holding an entry and one `sync_delta_ok` accepts. There
  is one accepted encoding of an interval of records.
* `sync_receive_deltas_accepted`: so the forward theorems
  (`sync_fits_iff`, `sync_apply_spec`, `sync_receive_deltas_msg`) hold for
  every accepted deltas message, not only for what `sync_send_changes` wrote: the
  outcome of `sync_receive_changes` is `Received` for the records from `seen` on,
  for every fuel from `len(src) + len(entries) + len(slots) + 17` on.
* `scan_records_at`: each record of an accepted message is in place, which
  is the hypothesis of `sync_fits_iff`, `sync_apply_spec`, `sync_apply_join`.

`sync_scan_canonical` and `scan_records_at` rest on `propext`,
`Classical.choice` and `Quot.sound` only; `sync_receive_deltas_accepted`
inherits the `bv_decide` certificate axioms of `sync_receive_deltas_msg`.

Not here: the full-state path (`sync_receive_state`, `sync_join`).
-/

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

namespace Oak.Stdlib.Crdt.SyncRefinement

open Oak.Stdlib.Crdt.MergeRefinement
open Oak.Stdlib.Crdt.MutatorRefinement
open Oak.Stdlib.Crdt.DotsMutatorRefinement
open Oak.Stdlib.Crdt.DotsAssignRefinement
open Oak.Stdlib.Crdt.VarintRefinement
open Oak.Stdlib.Varint (nbytes byteOf)

/-! ## One read -/

theorem getV_zero (src : Array UInt8) : getV src 0 = ⟨0, 0⟩ := by
  have h := enc_get_eq src 0 11 (Nat.le_refl _)
  rw [enc_get_zero] at h
  exact (Option.some.inj h).symm

/-- A read that succeeds started at a position that is not zero and
consumed the canonical bytes of the value. -/
theorem getV_canon (src : Array UInt8) (hs : src.size < 2 ^ 32) (o : UInt32) (h : (getV src o).next ≠ 0) :
    o ≠ 0 ∧ At src o.toNat (encV (getV src o).value) ∧
      (getV src o).next.toNat = o.toNat + (encV (getV src o).value).length := by
  obtain ⟨h1, h2, h3, h4⟩ := enc_get_canonical src hs o 12 (Nat.le_refl _) _ (enc_get_eq src o 12 (by omega)) h
  refine ⟨h1, ⟨by rw [encV_length]; omega, fun j hj => ?_⟩, by rw [encV_length]; exact h2⟩
  rw [encV_length] at hj
  simp [encV, List.getElem?_range hj, h4 j hj]

/-- The actor of the dot an item denotes is the item's actor, when that is
below `DOT_ACTOR_LIMIT`. -/
theorem actorOf_entryOf (item : SyncItem) (ha : item.actor.toNat < 65536) :
    actorOf (entryOf item) = item.actor := by
  have hM : DOT_SEQ_MAX.toNat = 2 ^ 48 - 1 := rfl
  have h48 : (48 : UInt64).toNat % 64 = 48 := rfl
  apply UInt64.toNat.inj
  rw [actorOf_toNat]
  unfold entryOf
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_and, UInt32.toNat_toUInt64,
    UInt64.toNat_toUInt32, hM, Nat.and_two_pow_sub_one_eq_mod, h48, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (a := item.actor.toNat) (by omega), Nat.mod_eq_of_lt (by omega), Nat.mul_comm,
    ← Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (by omega))]
  have := Nat.mod_lt item.seq.toNat (show 0 < 2 ^ 48 by omega)
  omega

/-- **An item the scan accepts is the encoding of its entry.** When the
three reads succeed, the actor is below `DOT_ACTOR_LIMIT` and the sequence
number within `DOT_SEQ_MAX`, the bytes read are exactly `encEntry` of the
entry the item denotes. -/
theorem item_canon (src : Array UInt8) (hs : src.size < 2 ^ 32) (o : UInt32) (hnx : (itemAt src o).next ≠ 0)
    (ha : (itemAt src o).actor.toNat < 65536) (hsq : (itemAt src o).seq ≤ DOT_SEQ_MAX) :
    o ≠ 0 ∧ At src o.toNat (encEntry (entryOf (itemAt src o))) ∧
      (itemAt src o).next.toNat = o.toNat + (encEntry (entryOf (itemAt src o))).length := by
  have hactor := actorOf_entryOf (itemAt src o) ha
  have hseq := dseq_entryOf (itemAt src o) hsq
  have hk : (entryOf (itemAt src o)).key = (getV src o).value := rfl
  have hav : (itemAt src o).actor = (getV src (getV src o).next).value := rfl
  have hsv : (itemAt src o).seq = (getV src (getV src (getV src o).next).next).value := rfl
  have hnv : (itemAt src o).next = (getV src (getV src (getV src o).next).next).next := rfl
  unfold encEntry
  rw [hactor, hseq, hk, hav, hsv, hnv]
  obtain ⟨c0, c1, c2⟩ := getV_canon src hs (getV src (getV src o).next).next hnx
  obtain ⟨b0, b1, b2⟩ := getV_canon src hs (getV src o).next c0
  obtain ⟨a0, a1, a2⟩ := getV_canon src hs o b0
  refine ⟨a0, ?_, ?_⟩
  · rw [At_append, At_append]
    refine ⟨⟨a1, ?_⟩, ?_⟩
    · rw [← a2]; exact b1
    · rw [List.length_append, ← Nat.add_assoc, ← a2, ← b2]; exact c1
  · rw [c2, b2, a2]
    simp only [List.length_append]
    omega

theorem posAfter_zero (src : Array UInt8) : ∀ n, posAfter src 0 n = 0 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [posAfter_succ]
    have : (itemAt src 0).next = 0 := by
      show (getV src (getV src (getV src 0).next).next).next = 0
      rw [getV_zero]
      show (getV src (getV src 0).next).next = 0
      rw [getV_zero]
      show (getV src 0).next = 0
      rw [getV_zero]
    rw [this]; exact ih

/-! ## The entries and the records of an accepted message -/

/-- The entry loop of `sync_scan_deltas`, backward: when it ends with `ok`
and a position that is not zero, the bytes it walked are the encodings of
the entries it read. -/
theorem scan_loop2_at (src : Array UInt8) (hs : src.size < 2 ^ 32) (actors : UInt32) (live : Bool)
    (items : UInt64) (fuel : Nat) :
    ∀ (at_ : UInt32) (ok ranged : Bool) (below : Dotted) (j : UInt64) (at' : UInt32) (ranged' : Bool)
      (below' : Dotted) (j' : UInt64), j.toNat ≤ items.toNat → at_.toNat ≤ src.size →
    sync_scan_deltas.loop2 src actors at_ ok ranged live items below j fuel =
      some (at', true, ranged', below', j') → at' ≠ 0 →
    At src at_.toNat ((entriesAt src at_ (items.toNat - j.toNat)).flatMap encEntry) ∧
      at'.toNat = at_.toNat + ((entriesAt src at_ (items.toNat - j.toNat)).flatMap encEntry).length := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ h; simp [sync_scan_deltas.loop2] at h
  | succ fuel ih =>
    intro at_ ok ranged below j at' ranged' below' j' hj hin h hat
    have hall := h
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
      rw [hd, entriesAt_succ, List.flatMap_cons, At_append, List.length_append]
      by_cases hok2 : (((((itemAt src at_).next != 0) && decide ((itemAt src at_).actor < DOT_ACTOR_LIMIT.toUInt64)) &&
          ((itemAt src at_).seq != 0)) && decide ((itemAt src at_).seq ≤ DOT_SEQ_MAX)) = true
      · simp only [hok2, ↓reduceIte, sync_entry_eq, dotted_less_eq, Option.bind_some, Option.pure_def] at h
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hok2
        obtain ⟨⟨⟨hnx, hact⟩, _⟩, hsm⟩ := hok2
        obtain ⟨_, hAt, hnext⟩ := item_canon src hs at_ hnx (by
          rw [UInt64.lt_iff_toNat_lt] at hact; exact hact) hsm
        have hin2 : (itemAt src at_).next.toNat ≤ src.size := by have := hAt.1; omega
        have key : ∀ (ok2 : Bool) (rg : Bool) (b : Dotted),
            sync_scan_deltas.loop2 src actors (itemAt src at_).next ok2 rg live items b (j + 1) fuel =
              some (at', true, ranged', below', j') →
            (At src at_.toNat (encEntry (entryOf (itemAt src at_))) ∧
              At src (at_.toNat + (encEntry (entryOf (itemAt src at_))).length)
                ((entriesAt src (itemAt src at_).next d).flatMap encEntry)) ∧
            at'.toNat = at_.toNat + ((encEntry (entryOf (itemAt src at_))).length +
              ((entriesAt src (itemAt src at_).next d).flatMap encEntry).length) := by
          intro ok2 rg b hrec
          obtain ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ (by omega) hin2 hrec hat
          rw [hd'] at h1 h2
          exact ⟨⟨hAt, by rw [← hnext]; exact h1⟩, by rw [h2, hnext]; omega⟩
        generalize (live && j == 0) = g at h
        cases g with
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.bind_some] at h
          exact key _ _ _ h
        | false =>
          simp only [Bool.not_false, ↓reduceIte, Option.bind_some] at h
          exact key _ _ _ h
      · have hok2' := eq_false_of_ne_true hok2
        simp only [hok2', Bool.false_eq_true, ↓reduceIte, Option.bind_some, Option.pure_def] at h
        obtain ⟨h1, _, _⟩ := scan_loop2 src actors live items fuel _ _ _ _ _ _ _ _ _ (by omega) h hat
        exact absurd h1 (by simp)
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, _, _, _⟩ := h
      simp only [Bool.true_and, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, not_and] at hc
      have hge : ¬ j < items := hc hat
      rw [UInt64.lt_iff_toNat_lt] at hge
      have hz : items.toNat - j.toNat = 0 := by omega
      rw [hz]
      exact ⟨At_nil src _ hin, rfl⟩

theorem recOfList_entries' (live : Bool) (es : List Dotted) (hl : live = true → es ≠ []) :
    (recOfList live es).entries = es := by
  cases live with
  | false => simp [recOfList, Rec.entries]
  | true =>
    cases es with
    | nil => exact absurd rfl (hl rfl)
    | cons e es => simp [recOfList, Rec.entries]

/-- The record read at `start` has the head read there. -/
theorem headOf_recAt (src : Array UInt8) (start : UInt32) : headOf (recAt src start) = (getV src start).value := by
  generalize hv : (getV src start).value = v
  have hio := itemsOf_eq v
  have hlen := entriesAt_length src (itemsOf v) (getV src start).next
  unfold recAt
  rw [hv]
  generalize entriesAt src (getV src start).next (itemsOf v) = es at hlen
  apply UInt64.toNat.inj
  unfold headOf
  rw [UInt64.toNat_ofNat']
  have hvlt := v.toNat_lt
  by_cases hl : ((v &&& (1 : UInt64)) == (1 : UInt64)) = true
  · have h1 := (live_iff v).mp hl
    rw [hl]
    cases es with
    | nil => simp at hlen; omega
    | cons e es =>
      simp only [List.length_cons] at hlen
      simp only [recOfList, ↓reduceIte, List.head?_cons, List.tail_cons, Option.toList_some, List.length_singleton]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
  · have h1 : ¬ v.toNat % 2 = 1 := fun hh => hl ((live_iff v).mpr hh)
    rw [eq_false_of_ne_true hl]
    simp only [recOfList, Bool.false_eq_true, ↓reduceIte, Option.toList_none, List.length_nil, Nat.add_zero]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

theorem entries_recAt (src : Array UInt8) (start : UInt32) :
    (recAt src start).entries = entriesAt src (getV src start).next (itemsOf (getV src start).value) := by
  unfold recAt
  apply recOfList_entries'
  intro hl he
  have h1 := (live_iff _).mp hl
  have h2 := itemsOf_eq (getV src start).value
  have := congrArg List.length he
  rw [entriesAt_length] at this
  simp at this
  omega

theorem entries_bytes (es : List Dotted) : es.length ≤ (es.flatMap encEntry).length := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have := encEntry_pos e
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    omega

theorem recsAt_length (src : Array UInt8) (n : Nat) : ∀ at_, (recsAt src at_ n).length = n := by
  induction n with
  | zero => intro _; rfl
  | succ n ih => intro at_; simp [recsAt, ih]

theorem WF_recsAt (src : Array UInt8) (n : Nat) : ∀ at_, WF src at_ n →
    ∀ r, r ∈ recsAt src at_ n → 0 < r.size ∧ r.ok = true := by
  induction n with
  | zero => intro _ _ r hr; cases hr
  | succ n ih =>
    intro at_ hwf r hr
    obtain ⟨h1, h2, h3⟩ := (WF_succ _ _ _).mp hwf
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨h1, h2⟩
    · exact ih _ h3 r hr

/-- The record loop of `sync_scan_deltas`, backward: when it ends with
`ok`, a position that is not zero and every record counted, the bytes it
walked are the encodings of the records it read. -/
theorem scan_loop1_at (src : Array UInt8) (hs : src.size < 2 ^ 32) (lo hi : UInt64) (actors : UInt32)
    (fuel : Nat) :
    ∀ (at_ : UInt32) (ok ranged : Bool) (n : UInt64) (at' : UInt32) (ranged' : Bool) (n' : UInt64),
    n.toNat ≤ (hi - lo).toNat → at_.toNat ≤ src.size →
    sync_scan_deltas.loop1 src lo hi actors at_ ok ranged n fuel = some (at', true, ranged', n') →
    at' ≠ 0 → n' = hi - lo →
    At src at_.toNat (encRecs (recsAt src at_ ((hi - lo).toNat - n.toNat))) ∧
      at'.toNat = at_.toNat + (encRecs (recsAt src at_ ((hi - lo).toNat - n.toNat))).length ∧
      ∀ r, r ∈ recsAt src at_ ((hi - lo).toNat - n.toNat) → r.size < 2 ^ 32 := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ h; simp [sync_scan_deltas.loop1] at h
  | succ fuel ih =>
    intro at_ ok ranged n at' ranged' n' hn hin h hat hn'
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
      obtain ⟨_, hok2, hat2⟩ := scan_loop1 src lo hi actors fuel at2 ok2 rg2 (n + 1) at' ranged' n' (by omega) h hat
        hn'
      subst hok2
      obtain ⟨hv, hpos, _⟩ := scan_loop2 src actors _ _ fuel _ _ _ _ 0 at2 rg2 b2 j2 (Nat.zero_le _) hl2 hat2
      have h00 : (0 : UInt64).toNat = 0 := rfl
      simp only [h00, Nat.sub_zero] at hpos
      have hI : (((getV src at_).value >>> (1 : UInt64)) + ((getV src at_).value &&& (1 : UInt64))).toNat =
          itemsOf (getV src at_).value := rfl
      rw [hI] at hpos
      have hitems : 0 < itemsOf (getV src at_).value := by
        rw [itemsOf_eq]
        have hne : (getV src at_).value.toNat ≠ 0 := by
          intro hz
          have : (getV src at_).value = 0 := UInt64.toNat.inj hz
          rw [this] at hv; simp at hv
        omega
      have hnx : (getV src at_).next ≠ 0 := by
        intro hz
        rw [hz, posAfter_zero] at hpos
        exact hat2 hpos
      obtain ⟨_, hAtH, hnext⟩ := getV_canon src hs at_ hnx
      obtain ⟨hAtE, hat2n⟩ := scan_loop2_at src hs actors _ _ fuel _ _ _ _ 0 at2 rg2 b2 j2 (Nat.zero_le _)
        (by have := hAtH.1; omega) hl2 hat2
      simp only [h00, Nat.sub_zero, hI] at hAtE hat2n
      have hrec : encRec (recAt src at_) = encV (getV src at_).value ++
          (entriesAt src (getV src at_).next (itemsOf (getV src at_).value)).flatMap encEntry := by
        unfold encRec; rw [headOf_recAt, entries_recAt]
      have hrAt : At src at_.toNat (encRec (recAt src at_)) := by
        rw [hrec, At_append]
        exact ⟨hAtH, by rw [← hnext]; exact hAtE⟩
      have hend : at2.toNat = at_.toNat + (encRec (recAt src at_)).length := by
        rw [hrec, List.length_append, hat2n, hnext]; omega
      have hre : recEnd src at_ = at2 := hpos.symm
      obtain ⟨d, hd⟩ : ∃ d, (hi - lo).toNat - n.toNat = d + 1 := ⟨(hi - lo).toNat - n.toNat - 1, by omega⟩
      have hd' : (hi - lo).toNat - (n + 1).toNat = d := by omega
      obtain ⟨i1, i2, i3⟩ := ih at2 true rg2 (n + 1) at' ranged' n' (by omega)
        (by have := hrAt.1; omega) h hat hn'
      rw [hd'] at i1 i2 i3
      rw [hd]
      simp only [recsAt, encRecs_cons, hre]
      refine ⟨?_, ?_, ?_⟩
      · rw [At_append]
        exact ⟨hrAt, by rw [← hend]; exact i1⟩
      · rw [i2, hend, List.length_append]; omega
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · have h1 := entries_bytes (recAt src at_).entries
          rw [Rec.entries_length] at h1
          have h2 : ((recAt src at_).entries.flatMap encEntry).length ≤ (encRec (recAt src at_)).length := by
            unfold encRec; rw [List.length_append]; omega
          have := hrAt.1
          omega
        · exact i3 r hr
    · have hc' := eq_false_of_ne_true hc
      simp only [hc', Bool.false_eq_true, ↓reduceIte, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, _, rfl⟩ := h
      have hz : (hi - lo).toNat - n.toNat = 0 := by rw [hn']; omega
      rw [hz]
      exact ⟨At_nil src _ hin, rfl, fun r hr => by cases hr⟩

/-! ## An accepted deltas message is the encoding of its records -/

theorem slen_le_bytes (rs : List Rec) : slen rs ≤ (encRecs rs).length := by
  induction rs with
  | nil => simp [slen]
  | cons r rs ih =>
    have h1 := entries_bytes r.entries
    rw [Rec.entries_length] at h1
    have h2 : (r.entries.flatMap encEntry).length ≤ (encRec r).length := by
      unfold encRec; rw [List.length_append]; omega
    rw [encRecs_cons, List.length_append]
    simp only [slen]
    omega

theorem u8_of_u32 (b : UInt8) (c : UInt32) (hc : c.toNat < 256) (h : b.toUInt32 = c) : b = c.toUInt8 := by
  apply UInt8.toNat.inj
  have := congrArg UInt32.toNat h
  rw [UInt8.toNat_toUInt32] at this
  rw [UInt32.toNat_toUInt8, ← this]
  have := b.toNat_lt
  omega

/-- **A deltas message `sync_scan` accepts is canonical.** Its bytes are
exactly `msgOf lo hi rs` for the header's interval and the `hi - lo`
records read from the header's position (`recsAt`): the version, the type,
the shortest encodings of `lo` and `hi`, then each record as its head and
its entries, nothing else. The interval is not empty and ends within
`2^63 - 1`, and every record holds an entry and is one `sync_delta_ok`
accepts. So an interval of records has one accepted encoding, and what is
proved of a record or a message in place (`At`) holds for every accepted
deltas message. -/
theorem sync_scan_canonical (src : Array UInt8) (hs : src.size < 2 ^ 32) (actors : UInt32) (fuel : Nat)
    (head : SyncHead) (h : sync_scan src actors fuel = some (.Ok head)) (hk : head.kind = ENC_SYNC_DELTAS) :
    src.toList = msgOf head.lo head.hi (recsAt src head.at_ (head.hi.toNat - head.lo.toNat)) ∧
      head.at_.toNat = msgAt head.lo head.hi ∧ head.lo.toNat < head.hi.toNat ∧ head.hi.toNat ≤ 2 ^ 63 - 1 ∧
      ∀ r, r ∈ recsAt src head.at_ (head.hi.toNat - head.lo.toNat) →
        0 < r.size ∧ r.ok = true ∧ r.size < 2 ^ 32 := by
  have hN := size_toUInt32 src hs
  have hH : ENC_HEAD.toNat = 2 := rfl
  have hM : SYNC_SEQ_MAX.toNat = 2 ^ 63 - 1 := rfl
  unfold sync_scan at h
  simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_some] at h
  split at h
  · simp at h
  · rename_i hc1
    split at h
    · rename_i hc2
      rcases Option.bind_eq_some_iff.mp h with ⟨lo, hlo, h⟩
      rcases Option.bind_eq_some_iff.mp h with ⟨hi, hhi, h⟩
      have := enc_get_some _ _ _ _ hlo
      subst this
      have := enc_get_some _ _ _ _ hhi
      subst this
      split at h
      · cases h
      · rename_i hc3
        obtain ⟨h1, h2, h3, h4, h5, hwf⟩ := scan_deltas_wf _ _ _ _ _ _ _ h
        rw [UInt64.lt_iff_toNat_lt] at h4
        rw [UInt64.le_iff_toNat_le, hM] at h5
        have hnx : (getV src (getV src ENC_HEAD).next).next ≠ 0 := by
          intro hz; exact hc3 (by rw [hz]; rfl)
        obtain ⟨b0, b1, b2⟩ := getV_canon src hs _ hnx
        obtain ⟨_, a1, a2⟩ := getV_canon src hs ENC_HEAD b0
        rw [hH] at a1 a2
        have hsub : ((getV src (getV src ENC_HEAD).next).value - (getV src ENC_HEAD).value).toNat =
            (getV src (getV src ENC_HEAD).next).value.toNat - (getV src ENC_HEAD).value.toNat :=
          UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; omega)
        unfold sync_scan_deltas at h
        simp only [Option.bind_eq_bind] at h
        rcases Option.bind_eq_some_iff.mp h with ⟨⟨at', ok', rg', n'⟩, hl, h⟩
        simp only [Option.pure_def, Option.some.injEq] at h
        by_cases hc : (((ok' && (at' != 0)) && (at' == src.size.toUInt32)) && (n' ==
            (getV src (getV src ENC_HEAD).next).value - (getV src ENC_HEAD).value)) = true
        · simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hc
          obtain ⟨⟨⟨hok, hat⟩, hsz⟩, hn'⟩ := hc
          subst hok
          obtain ⟨i1, i2, i3⟩ := scan_loop1_at src hs _ _ actors fuel _ _ true 0 at' rg' n' (Nat.zero_le _)
            (by have := b1.1; omega) hl hat hn'
          have h00 : (0 : UInt64).toNat = 0 := rfl
          simp only [h00, Nat.sub_zero, hsub] at i1 i2 i3
          rw [h1, h2, h3]
          have hrest : ∀ r, r ∈ recsAt src (getV src (getV src ENC_HEAD).next).next
              ((getV src (getV src ENC_HEAD).next).value.toNat - (getV src ENC_HEAD).value.toNat) →
              0 < r.size ∧ r.ok = true ∧ r.size < 2 ^ 32 :=
            fun r hr => ⟨(WF_recsAt src _ _ hwf r hr).1, (WF_recsAt src _ _ hwf r hr).2, i3 r hr⟩
          generalize recsAt src (getV src (getV src ENC_HEAD).next).next
            ((getV src (getV src ENC_HEAD).next).value.toNat - (getV src ENC_HEAD).value.toNat) = rs
            at i1 i2 hrest ⊢
          simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, not_or, Decidable.not_not] at hc1
          have hb0 : src.getD 0 0 = ENC_VERSION.toUInt8 := u8_of_u32 _ _ (by decide) hc1.2
          have hb1 : src.getD 1 0 = ENC_SYNC_DELTAS.toUInt8 :=
            u8_of_u32 _ _ (by decide) (by simpa using hc2)
          have hsize2 : 2 ≤ src.size := by
            have := hc1.1
            rw [UInt32.lt_iff_toNat_lt, hN, hH] at this
            omega
          have hhead : At src 0 [ENC_VERSION.toUInt8, ENC_SYNC_DELTAS.toUInt8] := by
            refine ⟨by simp; omega, fun j hj => ?_⟩
            simp only [List.length_cons, List.length_nil] at hj
            have : j = 0 ∨ j = 1 := by omega
            rcases this with rfl | rfl
            · simp [hb0]
            · simp [hb1]
          have hmsg : At src 0 (msgOf (getV src ENC_HEAD).value (getV src (getV src ENC_HEAD).next).value rs) := by
            unfold msgOf
            rw [At_append, At_append, At_append]
            simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
            refine ⟨⟨⟨hhead, a1⟩, ?_⟩, ?_⟩
            · rw [← a2]; exact b1
            · rw [← a2, ← b2]; exact i1
          have hat' : at'.toNat = src.size := by rw [hsz, hN]
          have hsrc : src.size = (msgOf (getV src ENC_HEAD).value (getV src (getV src ENC_HEAD).next).value
              rs).length := by
            rw [msgOf_length]; omega
          exact ⟨At_toList src _ hmsg hsrc, by unfold msgAt; omega, h4, h5, hrest⟩
        · simp [eq_false_of_ne_true hc] at h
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
            rw [← h] at hk
            have hk' : ENC_SYNC_STATE = ENC_SYNC_DELTAS := hk
            exact absurd hk' (by decide)

/-- **`sync_receive_changes` on any deltas message it accepts.** For bytes that
`sync_scan` accepts as a deltas message for the receiver's vector, a state
`dots_valid` accepts held without a cloud, a log with the invariant,
`lo ≤ seen < hi` and sequence numbers left: `sync_receive_changes` returns, for
every fuel from `len(src) + len(entries) + len(slots) + 17` on, and the
outcome is `Received` for the records the message reads as, from `seen`
on. Nothing is assumed about who wrote the bytes. -/
theorem sync_receive_deltas_accepted (src : Array UInt8) (hs : src.size < 2 ^ 32) (entries : Array Dotted)
    (count : UInt32) (vv : Array UInt64) (slots : Array SyncSlot) (log : SyncLog) (seen : UInt64)
    (scratch : Array Dotted) (scratch_vv : Array UInt64) (m : Model) (fuel : Nat) (head : SyncHead)
    (hscan : sync_scan src vv.size.toUInt32 fuel = some (.Ok head)) (hk : head.kind = ENC_SYNC_DELTAS)
    (he : entries.size < 2 ^ 32) (hv : vv.size < 2 ^ 32) (hcount : count.toNat ≤ entries.size)
    (c : DotsChecked (liveOf entries count vv [])) (href : Refines slots log m)
    (hlo : head.lo.toNat ≤ seen.toNat) (hhi : seen.toNat < head.hi.toNat)
    (hbound : m.next + (head.hi.toNat - seen.toNat) ≤ 2 ^ 63 - 1)
    (hf : src.size + entries.size + slots.size + 17 ≤ fuel) :
    Received entries count vv slots m seen
      ((recsAt src head.at_ (head.hi.toNat - head.lo.toNat)).drop (seen.toNat - head.lo.toNat)) scratch
      scratch_vv (sync_receive_changes entries count vv slots log seen src scratch scratch_vv fuel) := by
  obtain ⟨hlist, _, hlt, hmax, hall⟩ := sync_scan_canonical src hs _ fuel head hscan hk
  have hlen := recsAt_length src (head.hi.toNat - head.lo.toNat) head.at_
  generalize recsAt src head.at_ (head.hi.toNat - head.lo.toNat) = rs at hlist hall hlen ⊢
  have hsz : src.size = (msgOf head.lo head.hi rs).length := by rw [← hlist, Array.length_toList]
  have hsl : slen rs ≤ src.size := by
    have := slen_le_bytes rs
    rw [hsz, msgOf_length]; omega
  have hranged : rs.all (rangedRec vv.size.toUInt32) = true := by
    obtain ⟨at_, _, _, h3⟩ := sync_scan_msg src head.lo head.hi rs vv.size.toUInt32 hsz hs
      (At_of_toList _ _ hlist) hlt hmax hlen hall fuel (by omega)
    rw [hscan] at h3
    by_cases hr : rs.all (rangedRec vv.size.toUInt32) = true
    · exact hr
    · rw [if_neg hr] at h3
      simp at h3
  exact sync_receive_deltas_msg src head.lo head.hi rs hsz hs (At_of_toList _ _ hlist) hmax hlen hall entries
    count vv slots log seen scratch scratch_vv m hranged he hv hcount c href hlo hhi hbound fuel (by omega)

/-- Each record of a run in place is in place, after the records before
it. -/
theorem At_record (src : Array UInt8) : ∀ (rs : List Rec) (o k : Nat) (hk : k < rs.length),
    At src o (encRecs rs) → At src (o + (encRecs (rs.take k)).length) (encRec rs[k]) := by
  intro rs
  induction rs with
  | nil => intro _ _ hk; simp at hk
  | cons r rs ih =>
    intro o k hk h
    rw [encRecs_cons, At_append] at h
    cases k with
    | zero => simpa [encRecs] using h.1
    | succ k =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hk
      have := ih (o + (encRec r).length) k hk h.2
      simp only [List.take_succ_cons, encRecs_cons, List.length_append, List.getElem_cons_succ]
      rw [← Nat.add_assoc]; exact this

/-- **Every record of an accepted deltas message is in place**: the
hypothesis of `sync_fits_iff`, `sync_apply_spec` and `sync_apply_join`
holds at each record of a message `sync_scan` accepts, with the record the
message reads as there. -/
theorem scan_records_at (src : Array UInt8) (hs : src.size < 2 ^ 32) (actors : UInt32) (fuel : Nat)
    (head : SyncHead) (h : sync_scan src actors fuel = some (.Ok head)) (hk : head.kind = ENC_SYNC_DELTAS)
    (k : Nat) (hlt : k < head.hi.toNat - head.lo.toNat) :
    ∃ r, (recsAt src head.at_ (head.hi.toNat - head.lo.toNat))[k]? = some r ∧ 0 < r.size ∧ r.ok = true ∧
      r.size < 2 ^ 32 ∧
      At src (head.at_.toNat + (encRecs ((recsAt src head.at_ (head.hi.toNat - head.lo.toNat)).take k)).length)
        (encRec r) := by
  obtain ⟨hlist, hat, _, _, hall⟩ := sync_scan_canonical src hs actors fuel head h hk
  have hlen := recsAt_length src (head.hi.toNat - head.lo.toNat) head.at_
  generalize recsAt src head.at_ (head.hi.toNat - head.lo.toNat) = rs at hlist hall hlen ⊢
  have hmsg := At_of_toList _ _ hlist
  unfold msgOf at hmsg
  rw [At_append] at hmsg
  have h2 := hmsg.2
  simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at h2
  have hpos : head.at_.toNat = 2 + (encV head.lo).length + (encV head.hi).length := by rw [hat]; rfl
  rw [← hpos] at h2
  have hk' : k < rs.length := by omega
  obtain ⟨h0, hok, hsz⟩ := hall rs[k] (List.getElem_mem hk')
  exact ⟨rs[k], List.getElem?_eq_getElem hk', h0, hok, hsz, At_record src rs _ k hk' h2⟩

end Oak.Stdlib.Crdt.SyncRefinement
