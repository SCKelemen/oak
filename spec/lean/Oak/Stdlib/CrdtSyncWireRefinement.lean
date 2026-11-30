import Oak.Stdlib.CrdtSyncRelogRefinement

/-!
# Oak.Stdlib.CrdtSyncWireRefinement — the deltas message, and its scan

Continues `CrdtSyncRelogRefinement.lean` over the same extraction
(`stdlib/crdt_sync.oak`). `scan_cases` there says what `sync_scan` checked
of a message it accepted; this module is the other direction: bytes that
are the encoding of records are accepted, with the header and the records
that were encoded.

* **The wire format as lists of bytes** (section 15.3 of
  `docs/spec/106-crdt.md`): `encV` (canonical LEB128), `encEntry` (key, the
  dot's actor, the dot's sequence number), `encRec` (head, entries),
  `msgOf lo hi rs` (`01 0A lo hi`, then the records).
* `At src o L`: the bytes of `src` from `o` on are `L`, with `At_append`
  and the frame rule `At_frame`. `getV_at`, `itemAt_at`, `recAt_at`,
  `recsAt_at`: the extracted readers return what is in place.
* `scan_fwd2`, `scan_fwd1`: the two loops of `sync_scan_deltas` on entries
  and records that are in place.
* `sync_scan_msg`: on bytes that are exactly `msgOf lo hi rs`, `sync_scan`
  returns the header `(deltas, lo, hi)` when every dot names an actor below
  `actors` and `ActorOutOfRange` otherwise, and the records at the position
  in the header read back as `rs`.
-/

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

namespace Oak.Stdlib.Crdt.SyncRefinement

open Oak.Stdlib.Crdt.MergeRefinement
open Oak.Stdlib.Crdt.MutatorRefinement
open Oak.Stdlib.Crdt.VarintRefinement
open Oak.Stdlib.Varint (nbytes byteOf)

/-! ## Bytes at a position -/

/-- The canonical LEB128 bytes of `v`. -/
def encV (v : UInt64) : List UInt8 :=
  (List.range (nbytes v.toNat)).map (fun j => (byteOf v.toNat j).toUInt8)

theorem encV_length (v : UInt64) : (encV v).length = nbytes v.toNat := by simp [encV]

theorem encV_pos (v : UInt64) : 1 ≤ (encV v).length := by
  rw [encV_length]; exact Varint.nbytes_pos _

theorem encV_le (v : UInt64) : (encV v).length ≤ 10 := by
  rw [encV_length]; exact Varint.nbytes_le_ten _ (UInt64.toNat_lt v)

/-- The bytes of `src` from `o` on are `L`, inside `src`. -/
def At (src : Array UInt8) (o : Nat) (L : List UInt8) : Prop :=
  o + L.length ≤ src.size ∧ ∀ j, j < L.length → L[j]? = some (src.getD (o + j) 0)

theorem At_nil (src : Array UInt8) (o : Nat) (h : o ≤ src.size) : At src o [] :=
  ⟨by simpa using h, fun j hj => by simp at hj⟩

theorem At_append (src : Array UInt8) (o : Nat) (A B : List UInt8) :
    At src o (A ++ B) ↔ At src o A ∧ At src (o + A.length) B := by
  constructor
  · rintro ⟨h1, h2⟩
    rw [List.length_append] at h1
    refine ⟨⟨by omega, fun j hj => ?_⟩, ⟨by omega, fun j hj => ?_⟩⟩
    · have := h2 j (by rw [List.length_append]; omega)
      rwa [List.getElem?_append_left hj] at this
    · have := h2 (A.length + j) (by rw [List.length_append]; omega)
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at this
      rw [this, Nat.add_assoc]
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨by rw [List.length_append]; omega, fun j hj => ?_⟩
    rw [List.length_append] at hj
    by_cases hja : j < A.length
    · rw [List.getElem?_append_left hja]; exact h2 j hja
    · rw [List.getElem?_append_right (by omega), h4 (j - A.length) (by omega)]
      have : o + A.length + (j - A.length) = o + j := by omega
      rw [this]

/-- The frame rule: bytes that are not touched stay what they were. -/
theorem At_frame {a b : Array UInt8} {o : Nat} {L : List UInt8} (h : At a o L) (hsz : a.size ≤ b.size)
    (hsame : ∀ j, o ≤ j → j < o + L.length → b.getD j 0 = a.getD j 0) : At b o L :=
  ⟨by have := h.1; omega, fun j hj => by rw [h.2 j hj, hsame _ (by omega) (by omega)]⟩

/-- `enc_get` reads an encoding that is in place. -/
theorem getV_at (src : Array UInt8) (hs : src.size < 2 ^ 32) (o : UInt32) (ho : o ≠ 0) (v : UInt64)
    (h : At src o.toNat (encV v)) :
    ∃ nx, getV src o = ⟨v, nx⟩ ∧ nx.toNat = o.toNat + (encV v).length := by
  rw [encV_length]
  obtain ⟨nx, hget, hnx⟩ := enc_get_encoded src hs o ho v
    (by have := h.1; rw [encV_length] at this; exact this)
    (fun j hj => by
      have := h.2 j (by rw [encV_length]; exact hj)
      rw [encV, List.getElem?_map, List.getElem?_range hj] at this
      exact (Option.some.inj this).symm) 12 (Nat.le_refl _)
  rw [enc_get_eq src o 12 (by omega)] at hget
  exact ⟨nx, Option.some.inj hget, hnx⟩

/-! ## Entries -/

/-- The actor of an entry's dot, as `sync_record_put` writes it. -/
def actorOf (e : Dotted) : UInt64 := (e.dot >>> (48 : UInt64)).toUInt32.toUInt64

/-- The bytes of an entry: key, the dot's actor, the dot's sequence number. -/
def encEntry (e : Dotted) : List UInt8 := encV e.key ++ encV (actorOf e) ++ encV (dseq e.dot)

theorem encEntry_length (e : Dotted) :
    (encEntry e).length = (encV e.key).length + (encV (actorOf e)).length + (encV (dseq e.dot)).length := by
  simp [encEntry]; omega

theorem encEntry_pos (e : Dotted) : 1 ≤ (encEntry e).length := by
  have := encV_pos e.key
  rw [encEntry_length]; omega

theorem encEntry_le (e : Dotted) : (encEntry e).length ≤ 30 := by
  have := encV_le e.key
  have := encV_le (actorOf e)
  have := encV_le (dseq e.dot)
  rw [encEntry_length]; omega

theorem actorOf_toNat (e : Dotted) : (actorOf e).toNat = e.dot.toNat / 2 ^ 48 := by
  have hlt := e.dot.toNat_lt
  have h1 : (e.dot >>> (48 : UInt64)).toNat = e.dot.toNat / 2 ^ 48 := by
    rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; rfl
  unfold actorOf
  rw [UInt32.toNat_toUInt64, UInt64.toNat_toUInt32, h1]
  exact Nat.mod_eq_of_lt (by omega)

theorem actorOf_lt (e : Dotted) : (actorOf e).toNat < 65536 := by
  have hlt := e.dot.toNat_lt
  rw [actorOf_toNat]; omega

theorem dseq_toNat (d : UInt64) : (dseq d).toNat = d.toNat % 2 ^ 48 := by
  unfold dseq
  rw [UInt64.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod _ 48

/-- Unpacking a dot and packing it again gives the dot. -/
theorem entryOf_fields (e : Dotted) (nx : UInt32) : entryOf ⟨e.key, actorOf e, dseq e.dot, nx⟩ = e := by
  have hlt := e.dot.toNat_lt
  have ha := actorOf_toNat e
  have hal := actorOf_lt e
  have hd := dseq_toNat e.dot
  have hM : DOT_SEQ_MAX.toNat = 2 ^ 48 - 1 := rfl
  have h48 : (48 : UInt64).toNat % 64 = 48 := rfl
  unfold entryOf
  show (⟨e.key, _⟩ : Dotted) = e
  congr 1
  apply UInt64.toNat.inj
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_and, UInt32.toNat_toUInt64,
    UInt64.toNat_toUInt32, hM, Nat.and_two_pow_sub_one_eq_mod, h48, Nat.shiftLeft_eq, ha, hd]
  rw [Nat.mod_eq_of_lt (a := e.dot.toNat / 2 ^ 48) (by omega), Nat.mod_mod,
    Nat.mod_eq_of_lt (a := e.dot.toNat / 2 ^ 48 * 2 ^ 48) (by omega), Nat.mul_comm,
    ← Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (by omega)), Nat.div_add_mod]

/-- `sync_item` reads an entry that is in place. -/
theorem itemAt_at (src : Array UInt8) (hs : src.size < 2 ^ 32) (o : UInt32) (ho : o ≠ 0) (e : Dotted)
    (h : At src o.toNat (encEntry e)) :
    ∃ nx, itemAt src o = ⟨e.key, actorOf e, dseq e.dot, nx⟩ ∧ nx.toNat = o.toNat + (encEntry e).length := by
  unfold encEntry at h
  rw [At_append, At_append] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have h00 : (0 : UInt32).toNat = 0 := rfl
  obtain ⟨n1, hg1, hn1⟩ := getV_at src hs o ho e.key h1
  have hp1 := encV_pos e.key
  have hn1' : n1 ≠ 0 := fun hh => by rw [hh, h00] at hn1; omega
  rw [← hn1] at h2
  obtain ⟨n2, hg2, hn2⟩ := getV_at src hs n1 hn1' (actorOf e) h2
  have hn2' : n2 ≠ 0 := fun hh => by rw [hh, h00] at hn2; omega
  rw [List.length_append, ← Nat.add_assoc, ← hn1, ← hn2] at h3
  obtain ⟨n3, hg3, hn3⟩ := getV_at src hs n2 hn2' (dseq e.dot) h3
  refine ⟨n3, ?_, by rw [encEntry_length]; omega⟩
  unfold itemAt
  rw [hg1]
  simp only
  rw [hg2]
  simp only
  rw [hg3]

/-- Reading the entries of a run that is in place gives the entries and the
position after them. -/
theorem entriesAt_at (src : Array UInt8) (hs : src.size < 2 ^ 32) :
    ∀ (es : List Dotted) (o : UInt32), o ≠ 0 → At src o.toNat (es.flatMap encEntry) →
    entriesAt src o es.length = es ∧
      (posAfter src o es.length).toNat = o.toNat + (es.flatMap encEntry).length := by
  intro es
  induction es with
  | nil => intro o _ _; exact ⟨rfl, rfl⟩
  | cons e es ih =>
    intro o ho h
    rw [List.flatMap_cons, At_append] at h
    obtain ⟨nx, hit, hnx⟩ := itemAt_at src hs o ho e h.1
    have h00 : (0 : UInt32).toNat = 0 := rfl
    have hpe := encEntry_pos e
    have hnx' : nx ≠ 0 := fun hh => by rw [hh, h00] at hnx; omega
    have h2 := h.2
    rw [← hnx] at h2
    obtain ⟨ih1, ih2⟩ := ih nx hnx' h2
    simp only [List.length_cons, entriesAt_succ, posAfter_succ, hit, List.flatMap_cons, List.length_append]
    refine ⟨by rw [entryOf_fields, ih1], ?_⟩
    rw [ih2]; omega

/-! ## Records -/

/-- The entries of a record in message order: the new entry, then the
removed ones. -/
def Rec.entries (r : Rec) : List Dotted := r.live.toList ++ r.dead

theorem Rec.entries_length (r : Rec) : r.entries.length = r.size := by simp [Rec.entries, Rec.size]

/-- The head of a record: twice the number of removed entries, plus one for
a new entry. -/
def headOf (r : Rec) : UInt64 := UInt64.ofNat (2 * r.dead.length + r.live.toList.length)

/-- The bytes of a record: the head, then the entries. -/
def encRec (r : Rec) : List UInt8 := encV (headOf r) ++ r.entries.flatMap encEntry

/-- The bytes of a run of records. -/
def encRecs (rs : List Rec) : List UInt8 := rs.flatMap encRec

theorem recOfList_entries (r : Rec) : recOfList r.live.isSome r.entries = r := by
  obtain ⟨live, dead⟩ := r
  cases live <;> simp [recOfList, Rec.entries]

theorem live_le_one (r : Rec) : r.live.toList.length ≤ 1 := by cases r.live <;> simp

theorem headOf_toNat (r : Rec) (h : r.size < 2 ^ 32) :
    (headOf r).toNat = 2 * r.dead.length + r.live.toList.length := by
  have := live_le_one r
  unfold Rec.size at h
  unfold headOf
  rw [UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by omega)

theorem head_items (r : Rec) (h : r.size < 2 ^ 32) : itemsOf (headOf r) = r.size := by
  have := live_le_one r
  rw [itemsOf_eq, headOf_toNat r h]
  unfold Rec.size
  omega

theorem head_live (r : Rec) (h : r.size < 2 ^ 32) :
    ((headOf r &&& (1 : UInt64)) == (1 : UInt64)) = r.live.isSome := by
  have hv := headOf_toNat r h
  cases hl : r.live with
  | none =>
    rw [hl] at hv
    simp only [Option.toList_none, List.length_nil, Nat.add_zero] at hv
    apply Bool.eq_false_iff.mpr
    intro hh
    have := (live_iff _).mp hh
    omega
  | some e =>
    rw [hl] at hv
    simp only [Option.toList_some, List.length_singleton] at hv
    exact (live_iff _).mpr (by omega)

theorem head_ne_zero (r : Rec) (h : r.size < 2 ^ 32) (h0 : 0 < r.size) : (headOf r != 0) = true := by
  have hv := headOf_toNat r h
  have := live_le_one r
  rw [bne_iff_ne]
  intro he
  rw [he] at hv
  have h00 : (0 : UInt64).toNat = 0 := rfl
  unfold Rec.size at h0
  omega

theorem pos_of_ne_zero (o : UInt32) (h : o ≠ 0) : 0 < o.toNat := by
  apply Nat.pos_of_ne_zero
  intro hz
  exact h (UInt32.toNat.inj hz)

theorem ne_zero_of_pos (o : UInt32) (h : 0 < o.toNat) : o ≠ 0 := by
  intro he
  rw [he] at h
  exact Nat.lt_irrefl _ h

/-- A record that is in place reads back as itself, and ends where its
bytes end. -/
theorem recAt_at (src : Array UInt8) (hs : src.size < 2 ^ 32) (o : UInt32) (ho : o ≠ 0) (r : Rec)
    (hsz : r.size < 2 ^ 32) (h : At src o.toNat (encRec r)) :
    recAt src o = r ∧ (recEnd src o).toNat = o.toNat + (encRec r).length := by
  unfold encRec at h
  rw [At_append] at h
  obtain ⟨nx, hg, hnx⟩ := getV_at src hs o ho (headOf r) h.1
  have hp := encV_pos (headOf r)
  have hnx' : nx ≠ 0 := ne_zero_of_pos nx (by omega)
  have h2 := h.2
  rw [← hnx] at h2
  obtain ⟨e1, e2⟩ := entriesAt_at src hs r.entries nx hnx' h2
  rw [Rec.entries_length] at e1 e2
  unfold recAt recEnd encRec
  rw [hg]
  simp only
  rw [head_items r hsz, head_live r hsz, e1, e2, recOfList_entries, List.length_append]
  exact ⟨rfl, by omega⟩

/-- The `n` records read from `at_` on. -/
def recsAt (src : Array UInt8) : UInt32 → Nat → List Rec
  | _, 0 => []
  | at_, n + 1 => recAt src at_ :: recsAt src (recEnd src at_) n

theorem encRec_pos (r : Rec) : 1 ≤ (encRec r).length := by
  have := encV_pos (headOf r)
  unfold encRec
  rw [List.length_append]; omega

/-- A run of records that is in place reads back as itself. -/
theorem recsAt_at (src : Array UInt8) (hs : src.size < 2 ^ 32) :
    ∀ (rs : List Rec) (o : UInt32), o ≠ 0 → At src o.toNat (encRecs rs) → (∀ r ∈ rs, r.size < 2 ^ 32) →
    recsAt src o rs.length = rs := by
  intro rs
  induction rs with
  | nil => intro _ _ _ _; rfl
  | cons r rs ih =>
    intro o ho h hall
    unfold encRecs at h
    rw [List.flatMap_cons, At_append] at h
    obtain ⟨h1, h2⟩ := recAt_at src hs o ho r (hall r (List.mem_cons_self ..)) h.1
    have hp := encRec_pos r
    have h3 := h.2
    rw [← h2] at h3
    simp only [List.length_cons, recsAt]
    rw [h1, ih _ (ne_zero_of_pos _ (by omega)) h3 (fun r' hr' => hall r' (List.mem_cons_of_mem _ hr'))]

/-! ## The scan accepts what is in place -/

/-- The entry loop of `sync_scan_deltas`, forward: on entries that are in
place and pass the order check it reads them all, stays `ok`, and `ranged`
records whether every actor is below `actors`. -/
theorem scan_fwd2 (src : Array UInt8) (hs : src.size < 2 ^ 32) (actors : UInt32) (live : Bool) (items : UInt64) :
    ∀ (es : List Dotted) (fuel : Nat) (at_ : UInt32) (ranged : Bool) (below : Dotted) (j : UInt64),
    at_ ≠ 0 → At src at_.toNat (es.flatMap encEntry) → j.toNat + es.length = items.toNat →
    okFrom (live && j == 0) below es = true → es.length + 12 ≤ fuel →
    ∃ at' below' j', sync_scan_deltas.loop2 src actors at_ true ranged live items below j fuel =
        some (at', true, ranged && es.all (fun e => decide (actorOf e < actors.toUInt64)), below', j') ∧
      at'.toNat = at_.toNat + (es.flatMap encEntry).length := by
  intro es
  induction es with
  | nil =>
    intro fuel at_ ranged below j hat _ hj _ hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    unfold sync_scan_deltas.loop2
    have hcd : decide (j < items) = false :=
      decide_eq_false (by rw [UInt64.lt_iff_toNat_lt]; simp at hj; omega)
    simp only [hcd, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨at_, below, j, by simp, by simp⟩
  | cons e es ih =>
    intro fuel at_ ranged below j hat h hj hok hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    rw [List.flatMap_cons, At_append] at h
    obtain ⟨nx, hit, hnx⟩ := itemAt_at src hs at_ hat e h.1
    have hpe := encEntry_pos e
    have hnx' : nx ≠ 0 := ne_zero_of_pos nx (by omega)
    have h2 := h.2
    rw [← hnx] at h2
    simp only [List.length_cons] at hj hf
    have hilt := items.toNat_lt
    have hj1 := toNat_succ64 j (by omega)
    have hcd : decide (j < items) = true := decide_eq_true (UInt64.lt_iff_toNat_lt.mpr (by omega))
    have hj0 : ((j + 1) == 0) = false := by
      rw [beq_eq_false_iff_ne]; intro he
      have := congrArg UInt64.toNat he
      have h0 : (0 : UInt64).toNat = 0 := rfl
      rw [hj1, h0] at this; omega
    have hact : decide (actorOf e < DOT_ACTOR_LIMIT.toUInt64) = true :=
      decide_eq_true (by rw [UInt64.lt_iff_toNat_lt]; exact actorOf_lt e)
    have hmax : decide (dseq e.dot ≤ DOT_SEQ_MAX) = true :=
      decide_eq_true (by
        rw [UInt64.le_iff_toNat_le, dseq_toNat]
        show _ ≤ 2 ^ 48 - 1
        have := Nat.mod_lt e.dot.toNat (show 0 < 2 ^ 48 by omega)
        omega)
    have hnz : (nx != 0) = true := bne_iff_ne.mpr hnx'
    have hlen : (List.flatMap encEntry (e :: es)).length = (encEntry e).length + (es.flatMap encEntry).length := by
      rw [List.flatMap_cons, List.length_append]
    unfold sync_scan_deltas.loop2
    simp only [bne_iff_ne.mpr hat, hcd, Bool.and_self, Bool.true_and, ↓reduceIte, sync_item_eq src at_ f (by omega),
      hit, Option.bind_eq_bind, Option.bind_some, sync_entry_eq, entryOf_fields, dotted_less_eq, hnz, hact, hmax,
      Option.pure_def]
    generalize hg : (live && j == 0) = g at hok ⊢
    cases g with
    | true =>
      simp only [okFrom, Bool.and_eq_true] at hok
      obtain ⟨hds, hrest⟩ := hok
      simp only [hds, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.bind_some]
      obtain ⟨at', b', j', hl, hat'⟩ := ih f nx (ranged && decide (actorOf e < actors.toUInt64)) below (j + 1) hnx'
        h2 (by omega) (by rw [hj0, Bool.and_false]; exact hrest) (by omega)
      refine ⟨at', b', j', ?_, by rw [hat', hlen]; omega⟩
      simp only [Bool.and_self, ↓reduceIte, Option.bind_some, hl]
      simp [List.all_cons, Bool.and_assoc]
    | false =>
      simp only [okFrom, Bool.and_eq_true] at hok
      obtain ⟨⟨hds, hless⟩, hrest⟩ := hok
      simp only [hds, hless, Bool.not_false, ↓reduceIte, Option.bind_some]
      obtain ⟨at', b', j', hl, hat'⟩ := ih f nx (ranged && decide (actorOf e < actors.toUInt64)) e (j + 1) hnx'
        h2 (by omega) (by rw [hj0, Bool.and_false]; exact hrest) (by omega)
      refine ⟨at', b', j', ?_, by rw [hat', hlen]; omega⟩
      simp only [Bool.and_self, ↓reduceIte, Option.bind_some, hl]
      simp [List.all_cons, Bool.and_assoc]

/-- Every dot of the record names an actor below `actors`. -/
def rangedRec (actors : UInt32) (r : Rec) : Bool :=
  r.entries.all (fun e => decide (actorOf e < actors.toUInt64))

/-- The record loop of `sync_scan_deltas`, forward: on records that are in
place, each with an entry and one `sync_delta_ok` accepts, it reads them
all and stays `ok`. -/
theorem scan_fwd1 (src : Array UInt8) (hs : src.size < 2 ^ 32) (lo hi : UInt64) (actors : UInt32) :
    ∀ (rs : List Rec) (fuel : Nat) (at_ : UInt32) (ranged : Bool) (n : UInt64),
    at_ ≠ 0 → At src at_.toNat (encRecs rs) → n.toNat + rs.length = (hi - lo).toNat →
    (∀ r ∈ rs, 0 < r.size ∧ r.ok = true ∧ r.size < 2 ^ 32) → slen rs + 14 ≤ fuel →
    ∃ at', sync_scan_deltas.loop1 src lo hi actors at_ true ranged n fuel =
        some (at', true, ranged && rs.all (rangedRec actors), hi - lo) ∧
      at'.toNat = at_.toNat + (encRecs rs).length := by
  intro rs
  induction rs with
  | nil =>
    intro fuel at_ ranged n hat _ hn _ hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    unfold sync_scan_deltas.loop1
    have hnn : n = hi - lo := UInt64.toNat.inj (by simpa using hn)
    have hcd : decide (n < hi - lo) = false := decide_eq_false (by rw [hnn]; exact UInt64.lt_irrefl _)
    simp only [hcd, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨at_, by simp [hnn], by simp [encRecs]⟩
  | cons r rs ih =>
    intro fuel at_ ranged n hat h hn hall hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    obtain ⟨hr0, hrok, hrs⟩ := hall r (List.mem_cons_self ..)
    have hlen : (encRecs (r :: rs)).length = (encRec r).length + (encRecs rs).length := by
      unfold encRecs; rw [List.flatMap_cons, List.length_append]
    have hrlen : (encRec r).length = (encV (headOf r)).length + (r.entries.flatMap encEntry).length := by
      unfold encRec; rw [List.length_append]
    unfold encRecs at h
    rw [List.flatMap_cons, At_append] at h
    obtain ⟨h1, h2⟩ := h
    unfold encRec at h1
    rw [At_append] at h1
    obtain ⟨nx, hg, hnx⟩ := getV_at src hs at_ hat (headOf r) h1.1
    have hp := encV_pos (headOf r)
    have hnx' : nx ≠ 0 := ne_zero_of_pos nx (by omega)
    have h12 := h1.2
    rw [← hnx] at h12
    simp only [List.length_cons, slen] at hn hf
    have hok0 : okFrom (((headOf r &&& (1 : UInt64)) == (1 : UInt64)) && (0 : UInt64) == 0) ⟨0, 0⟩ r.entries = true := by
      have := ok_recOfList r.live.isSome r.entries
      rw [recOfList_entries] at this
      rw [head_live r hrs, show ((0 : UInt64) == 0) = true from rfl, Bool.and_true, ← this]
      exact hrok
    obtain ⟨at2, b2, j2, hl2, hat2⟩ := scan_fwd2 src hs actors ((headOf r &&& (1 : UInt64)) == (1 : UInt64))
      ((headOf r >>> (1 : UInt64)) + (headOf r &&& (1 : UInt64))) r.entries f nx ranged ⟨0, 0⟩ 0 hnx' h12
      (by
        rw [Rec.entries_length]
        show 0 + r.size = itemsOf (headOf r)
        rw [head_items r hrs]; omega) hok0 (by rw [Rec.entries_length]; omega)
    have hdlt := (hi - lo).toNat_lt
    have hn1 := toNat_succ64 n (by omega)
    have hcd : decide (n < hi - lo) = true := decide_eq_true (UInt64.lt_iff_toNat_lt.mpr (by omega))
    have h2' : At src at2.toNat (List.flatMap encRec rs) := by
      have : at2.toNat = at_.toNat + (encV (headOf r) ++ r.entries.flatMap encEntry).length := by
        rw [List.length_append]; omega
      rw [this]; exact h2
    obtain ⟨at', hl, hat'⟩ := ih f at2 (ranged && rangedRec actors r) (n + 1) (ne_zero_of_pos at2 (by omega)) h2'
      (by omega) (fun r' hr' => hall r' (List.mem_cons_of_mem _ hr')) (by omega)
    refine ⟨at', ?_, by rw [hat', hlen, hrlen]; omega⟩
    unfold sync_scan_deltas.loop1
    simp only [bne_iff_ne.mpr hat, hcd, Bool.and_self, Bool.true_and, ↓reduceIte, enc_get_eq src at_ f (by omega),
      hg, Option.bind_eq_bind, Option.bind_some, head_ne_zero r hrs hr0, hl2]
    have hl' : sync_scan_deltas.loop1 src lo hi actors at2 true
        (ranged && List.all r.entries fun e => decide (actorOf e < actors.toUInt64)) (n + 1) f =
        some (at', true, (ranged && rangedRec actors r && List.all rs (rangedRec actors)), hi - lo) := hl
    rw [hl']
    simp [List.all_cons, Bool.and_assoc]

/-- The bytes of a deltas message: the version, the type, the interval,
the records. -/
def msgOf (lo hi : UInt64) (rs : List Rec) : List UInt8 :=
  [ENC_VERSION.toUInt8, ENC_SYNC_DELTAS.toUInt8] ++ encV lo ++ encV hi ++ encRecs rs

/-- Where the records of a deltas message start. -/
def msgAt (lo hi : UInt64) : Nat := 2 + (encV lo).length + (encV hi).length

/-- **`sync_scan` accepts a deltas message that is the encoding of
records.** For bytes that are exactly `msgOf lo hi rs`, with `hi - lo`
records, each holding an entry and one `sync_delta_ok` accepts, and an
interval that is not empty and ends within `2^63 - 1`: `sync_scan` returns
the header `lo`, `hi` and the position of the first record when every dot
names an actor below `actors`, and `ActorOutOfRange` otherwise; and the
records at that position read back as `rs`. -/
theorem sync_scan_msg (src : Array UInt8) (lo hi : UInt64) (rs : List Rec) (actors : UInt32)
    (hsz : src.size = (msgOf lo hi rs).length) (hs : src.size < 2 ^ 32) (hat : At src 0 (msgOf lo hi rs))
    (hlt : lo.toNat < hi.toNat) (hmax : hi.toNat ≤ 2 ^ 63 - 1) (hn : rs.length = hi.toNat - lo.toNat)
    (hall : ∀ r ∈ rs, 0 < r.size ∧ r.ok = true ∧ r.size < 2 ^ 32) (fuel : Nat) (hf : slen rs + 14 ≤ fuel) :
    ∃ at_ : UInt32, at_.toNat = msgAt lo hi ∧ recsAt src at_ rs.length = rs ∧
      sync_scan src actors fuel = some (if rs.all (rangedRec actors) = true
        then .Ok ⟨ENC_SYNC_DELTAS, lo, hi, at_, ⟨0, 0, 0, 0⟩⟩ else .Err .ActorOutOfRange) := by
  have hH : ENC_HEAD.toNat = 2 := rfl
  have hN := size_toUInt32 src hs
  have hmlen : (msgOf lo hi rs).length = 2 + (encV lo).length + (encV hi).length + (encRecs rs).length := by
    simp [msgOf]; omega
  unfold msgOf at hat
  rw [At_append, At_append, At_append] at hat
  obtain ⟨⟨⟨hhead, hlo⟩, hhi⟩, hrecs⟩ := hat
  simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at hlo hhi hrecs
  have hb0 : src.getD 0 0 = ENC_VERSION.toUInt8 := by
    have := hhead.2 0 (by simp)
    simpa using this.symm
  have hb1 : src.getD 1 0 = ENC_SYNC_DELTAS.toUInt8 := by
    have := hhead.2 1 (by simp)
    simpa using this.symm
  obtain ⟨n1, hg1, hn1⟩ := getV_at src hs ENC_HEAD (by decide) lo (by rw [hH]; exact hlo)
  rw [hH] at hn1
  have hp1 := encV_pos lo
  have hp2 := encV_pos hi
  rw [← hn1] at hhi
  obtain ⟨n2, hg2, hn2⟩ := getV_at src hs n1 (ne_zero_of_pos n1 (by omega)) hi hhi
  have hn2' : n2 ≠ 0 := ne_zero_of_pos n2 (by omega)
  have hsub : (hi - lo).toNat = hi.toNat - lo.toNat :=
    UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; omega)
  have hrecs' : At src n2.toNat (encRecs rs) := by
    have : n2.toNat = 2 + (encV lo).length + (encV hi).length := by omega
    rw [this]; exact hrecs
  obtain ⟨at', hl, hat'⟩ := scan_fwd1 src hs lo hi actors rs fuel n2 true 0 hn2' hrecs'
    (by rw [hsub, hn]; show 0 + _ = _; omega) hall (by omega)
  refine ⟨n2, by unfold msgAt; omega, recsAt_at src hs rs n2 hn2' hrecs' (fun r hr => (hall r hr).2.2), ?_⟩
  have hc1 : decide (src.size.toUInt32 < ENC_HEAD) = false :=
    decide_eq_false (by rw [UInt32.lt_iff_toNat_lt, hN, hH]; omega)
  have hc2 : decide (lo < hi) = true := decide_eq_true (UInt64.lt_iff_toNat_lt.mpr hlt)
  have hc3 : decide (hi ≤ SYNC_SEQ_MAX) = true := decide_eq_true (by rw [UInt64.le_iff_toNat_le]; exact hmax)
  have hc4 : (at' == src.size.toUInt32) = true := by
    rw [beq_iff_eq]; apply UInt32.toNat.inj; rw [hN, hat', hsz, hmlen]; omega
  have hc5 : (at' != 0) = true := bne_iff_ne.mpr (ne_zero_of_pos at' (by omega))
  have hc6 : (n2 == 0) = false := beq_eq_false_iff_ne.mpr hn2'
  have hv : (ENC_VERSION.toUInt8.toUInt32 != ENC_VERSION) = false := by decide
  have hk : (ENC_SYNC_DELTAS.toUInt8.toUInt32 == ENC_SYNC_DELTAS) = true := by decide
  unfold sync_scan sync_scan_deltas
  simp only [hc1, hb0, hb1, hv, hk, Bool.or_self, Bool.false_eq_true, ↓reduceIte, enc_get_eq src _ fuel (by omega),
    hg1, hg2, hc6, Option.bind_eq_bind, Option.bind_some, Option.pure_def, hc2, hc3, Bool.and_self]
  rw [hl]
  simp only [Option.bind_some, hc5, hc4, Bool.true_and, beq_self_eq_true, Bool.and_self, ↓reduceIte]


end Oak.Stdlib.Crdt.SyncRefinement
