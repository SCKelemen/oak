import Oak.Stdlib.CrdtSyncLaws
import Oak.Stdlib.CrdtMutatorRefinement

/-!
# Oak.Stdlib.CrdtSyncRefinement — the log of the causal delta layer

`CrdtSyncLaws.lean` proves the protocol's statements on hand-written
models and the failure frames of the extraction. This module connects the
extracted log functions of `stdlib/crdt_sync.oak` (`CrdtExtracted.lean`) to
a model of the log that mirrors the variables `c`, `base` and `D` of
`spec/tla/crdt/CausalSync.tla`.

* **The model** (`Model`): the number of the next change, the number of the
  oldest logged change, and the logged deltas, oldest first. Its steps are
  the ones of the TLA+ module: `Model.start` (`sync_open`, and `Crash`),
  `Model.record` (`Record`), `Model.trim` (`Trim`, taken `k` times, and
  `GC`).
* **The invariant and the abstraction** (`Refines slots log m`): the storage
  is addressable by a `u32`, the live slot count is within it, `log.next`
  and `log.base` are the model's numbers, the model's records are numbered
  `base .. next - 1` without a gap (`LogCovers` of the TLA+ module),
  `next ≤ 2^63 - 1`, every record holds at least one entry and is one
  `sync_delta_ok` accepts, and the first `log.slots` slots are the records
  in order, each as its new entry (bit 63 of `seq` set) followed by its
  removed entries, all under the record's number.
* `sync_open_refines`: `sync_open` establishes it.
* `sync_record_*`: `sync_record` is total on a log with the invariant; each
  refusal is characterized and writes nothing; a delta that changed nothing
  returns the log; otherwise the result refines `record` followed by `k`
  `trim` steps, where `k` is the least number of oldest records whose
  removal makes the new record fit the storage.
* `sync_collect_spec`: `sync_collect` computes the least of `log.next` and
  the acknowledged counters (`lowOf`), and drops exactly the records
  numbered below it.

`CrdtSyncReceiveRefinement.lean` continues with `sync_ack` and the guard of
`sync_receive_changes`.

Every theorem is over the extracted functions, for every input that meets
the stated hypotheses and every sufficient fuel.
-/

set_option maxRecDepth 8000

namespace Oak.Stdlib.Crdt.SyncRefinement

open Oak.Stdlib.Crdt.MergeRefinement
open Oak.Stdlib.Crdt.MutatorRefinement

/-! ## The model -/

/-- A logged delta: the entry it added, if any, and the entries it removed. -/
structure Rec where
  live : Option Dotted
  dead : List Dotted

/-- The number of slots a record takes. -/
def Rec.size (r : Rec) : Nat := r.live.toList.length + r.dead.length

/-- The sequence-number part of a dot (`dot_seq`). -/
def dseq (dot : UInt64) : UInt64 := dot &&& DOT_SEQ_MAX

/-- `dotted_less`. -/
def dless (x y : Dotted) : Bool := decide (x.key < y.key) || (x.key == y.key && decide (x.dot < y.dot))

/-- The removed entries name real dots and increase strictly; `prev` is the
entry before the first, if there is one. -/
def okDead : Option Dotted → List Dotted → Bool
  | _, [] => true
  | prev, e :: es =>
    (dseq e.dot != 0 && (match prev with | none => true | some p => dless p e)) && okDead (some e) es

/-- What `sync_delta_ok` accepts. -/
def Rec.ok (r : Rec) : Bool :=
  (match r.live with | none => true | some e => dseq e.dot != 0) && okDead none r.dead

/-- The slot of a record's new entry: bit 63 of `seq` marks it. -/
def liveSlot (n : UInt64) (e : Dotted) : SyncSlot := ⟨n ||| SYNC_LIVE, e.key, e.dot⟩

/-- The slot of a removed entry. -/
def deadSlot (n : UInt64) (e : Dotted) : SyncSlot := ⟨n, e.key, e.dot⟩

/-- The slots of the record numbered `n`. -/
def slotsOf (n : UInt64) (r : Rec) : List SyncSlot :=
  r.live.toList.map (liveSlot n) ++ r.dead.map (deadSlot n)

/-- The slots of the records numbered `n`, `n + 1`, …. -/
def flat : UInt64 → List Rec → List SyncSlot
  | _, [] => []
  | n, r :: rs => slotsOf n r ++ flat (n + 1) rs

/-- The slots a list of records takes. -/
def slen : List Rec → Nat
  | [] => 0
  | r :: rs => r.size + slen rs

/-- The log of `CausalSync.tla`: `next` is `c`, `base` is `base`, `recs` is
`D` in the order of its numbers. -/
structure Model where
  next : Nat
  base : Nat
  recs : List Rec

/-- `sync_open(next)`: the log of a replica that starts or restarts. -/
def Model.start (next : Nat) : Model := ⟨next, next, []⟩

/-- `Record` of the TLA+ module: the change gets the number `next`. -/
def Model.record (m : Model) (r : Rec) : Model := ⟨m.next + 1, m.base, m.recs ++ [r]⟩

/-- `k` steps of `Trim`: the `k` oldest records leave. With `k` one more
than the number of records the log is cut: it holds nothing and starts at
`next`. -/
def Model.trim (m : Model) (k : Nat) : Model := ⟨m.next, m.base + k, m.recs.drop k⟩

/-- The sequence-number part of a slot (`sync_seq`). -/
def sq (s : SyncSlot) : UInt64 := s.seq &&& SYNC_SEQ_MAX

/-- **The invariant of a log, and its abstraction.** -/
structure Refines (slots : Array SyncSlot) (log : SyncLog) (m : Model) : Prop where
  size : slots.size < 2 ^ 32
  fits : log.slots.toNat ≤ slots.size
  next : log.next.toNat = m.next
  base : log.base.toNat = m.base
  covers : m.base + m.recs.length = m.next
  bound : m.next ≤ 2 ^ 63 - 1
  nonempty : ∀ r ∈ m.recs, 0 < r.size
  ok : ∀ r ∈ m.recs, r.ok = true
  slots : slots.toList.take log.slots.toNat = flat log.base m.recs

/-! ## Lists of records -/

theorem slotsOf_length (n : UInt64) (r : Rec) : (slotsOf n r).length = r.size := by
  simp [slotsOf, Rec.size]

theorem flat_length (rs : List Rec) : ∀ n, (flat n rs).length = slen rs := by
  induction rs with
  | nil => intro n; rfl
  | cons r rs ih => intro n; simp [flat, slen, slotsOf_length, ih]

theorem slen_append (a b : List Rec) : slen (a ++ b) = slen a + slen b := by
  induction a with
  | nil => simp [slen]
  | cons r a ih => simp [slen, ih]; omega

theorem slen_take_le (rs : List Rec) (k : Nat) : slen (rs.take k) ≤ slen rs := by
  have h := slen_append (rs.take k) (rs.drop k)
  rw [List.take_append_drop] at h
  omega

theorem slen_split (rs : List Rec) (k : Nat) : slen rs = slen (rs.take k) + slen (rs.drop k) := by
  have h := slen_append (rs.take k) (rs.drop k)
  rw [List.take_append_drop] at h
  exact h

theorem slen_take_succ (rs : List Rec) (k : Nat) (hk : k < rs.length) :
    slen (rs.take (k + 1)) = slen (rs.take k) + rs[k].size := by
  rw [List.take_succ_eq_append_getElem hk, slen_append]
  simp [slen]

theorem slen_take_all (rs : List Rec) (k : Nat) (hk : rs.length ≤ k) : slen (rs.take k) = slen rs := by
  rw [List.take_of_length_le hk]

theorem slen_take_mono (rs : List Rec) (j k : Nat) (h : j ≤ k) : slen (rs.take j) ≤ slen (rs.take k) := by
  have h1 := slen_take_le (rs.take k) j
  rw [List.take_take, Nat.min_eq_left h] at h1
  exact h1

/-- A position inside the slots lies in one record. -/
theorem slen_locate (rs : List Rec) : ∀ d, 0 < d → d ≤ slen rs →
    ∃ k, k < rs.length ∧ slen (rs.take k) < d ∧ d ≤ slen (rs.take (k + 1)) := by
  induction rs with
  | nil => intro d h0 h; simp [slen] at h; omega
  | cons r rs ih =>
    intro d h0 h
    by_cases hd : d ≤ r.size
    · exact ⟨0, by simp, by simpa [slen] using h0, by simpa [slen] using hd⟩
    · obtain ⟨k, hk, h1, h2⟩ := ih (d - r.size) (by omega) (by simp [slen] at h; omega)
      refine ⟨k + 1, by simpa using hk, ?_, ?_⟩
      · simp [slen]; omega
      · simp [slen]; omega

theorem flat_append (a b : List Rec) : ∀ n : UInt64,
    flat n (a ++ b) = flat n a ++ flat (n + UInt64.ofNat a.length) b := by
  induction a with
  | nil => intro n; simp [flat]
  | cons r a ih =>
    intro n
    simp only [List.cons_append, flat, ih, List.append_assoc, List.length_cons]
    congr 3
    apply UInt64.toNat.inj
    simp [UInt64.toNat_add, UInt64.toNat_ofNat']
    omega

theorem sq_live (n : UInt64) (h : n ≤ 9223372036854775807) :
    (n ||| 9223372036854775808) &&& 9223372036854775807 = n := by
  apply UInt64.toNat.inj
  rw [UInt64.le_iff_toNat_le] at h
  have h' : n.toNat < 2 ^ 63 := by
    have : (9223372036854775807 : UInt64).toNat = 2 ^ 63 - 1 := rfl
    omega
  have hor := Nat.two_pow_add_eq_or_of_lt h' 1
  rw [Nat.mul_one] at hor
  rw [UInt64.toNat_and, UInt64.toNat_or]
  show (n.toNat ||| 2 ^ 63) &&& (2 ^ 63 - 1) = n.toNat
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.or_comm, ← hor]
  omega

theorem sq_dead (n : UInt64) (h : n ≤ 9223372036854775807) : n &&& 9223372036854775807 = n := by
  apply UInt64.toNat.inj
  rw [UInt64.le_iff_toNat_le] at h
  rw [UInt64.toNat_and]
  show n.toNat &&& (2 ^ 63 - 1) = n.toNat
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt (by have : (9223372036854775807 : UInt64).toNat = 2 ^ 63 - 1 := rfl; omega)

theorem le_max_of_toNat (n : UInt64) (h : n.toNat ≤ 2 ^ 63 - 1) : n ≤ 9223372036854775807 := by
  rw [UInt64.le_iff_toNat_le]; exact h

/-- Every slot of the record numbered `n` carries the number `n`. -/
theorem sq_slotsOf (n : UInt64) (r : Rec) (hn : n.toNat ≤ 2 ^ 63 - 1) :
    ∀ s ∈ slotsOf n r, sq s = n := by
  intro s hs
  simp only [slotsOf, List.mem_append, List.mem_map] at hs
  rcases hs with ⟨e, _, rfl⟩ | ⟨e, _, rfl⟩
  · exact sq_live n (le_max_of_toNat n hn)
  · exact sq_dead n (le_max_of_toNat n hn)

/-- The slots of the `k`-th record carry the number `n + k`. -/
theorem flat_seq (rs : List Rec) : ∀ (n : UInt64) (k i : Nat), k < rs.length →
    n.toNat + rs.length ≤ 2 ^ 63 → slen (rs.take k) ≤ i → i < slen (rs.take (k + 1)) →
    ∃ s, (flat n rs)[i]? = some s ∧ (sq s).toNat = n.toNat + k := by
  induction rs with
  | nil => intro n k i hk; simp at hk
  | cons r rs ih =>
    intro n k i hk hb h1 h2
    have hlen : (slotsOf n r).length = r.size := slotsOf_length n r
    cases k with
    | zero =>
      have hi : i < r.size := by simpa [slen] using h2
      have hi' : i < (slotsOf n r).length := by omega
      refine ⟨(slotsOf n r)[i], ?_, ?_⟩
      · simp only [flat]
        rw [List.getElem?_append_left hi', List.getElem?_eq_getElem hi']
      · rw [sq_slotsOf n r (by simp at hb; omega) _ (List.getElem_mem hi')]; rfl
    | succ k =>
      have hn1 : (n + 1).toNat = n.toNat + 1 := toNat_succ64 n (by simp at hb; omega)
      simp only [List.take_succ_cons, slen] at h1 h2
      obtain ⟨s, hs, hq⟩ := ih (n + 1) k (i - r.size) (by simpa using hk)
        (by simp at hb; omega) (by omega) (by omega)
      refine ⟨s, ?_, by rw [hq, hn1]; omega⟩
      simp only [flat]
      rw [List.getElem?_append_right (by omega), hlen]
      exact hs

/-! ## Reading the slots of a log -/

theorem toList_getElem? {α : Type} (xs : Array α) (d : α) (p : Nat) (hp : p < xs.size) :
    xs.toList[p]? = some (xs.getD p d) := by
  rw [getD_getElem xs p d hp]; simp [hp]

/-- A prefix of an array is the list that agrees with it position by
position. -/
theorem take_eq_of_getD {α : Type} (xs : Array α) (d : α) (n : Nat) (hn : n ≤ xs.size) (L : List α)
    (hL : L.length = n) (h : ∀ p, p < n → L[p]? = some (xs.getD p d)) : xs.toList.take n = L := by
  apply List.ext_getElem?
  intro p
  by_cases hp : p < n
  · rw [List.getElem?_take_of_lt hp, toList_getElem? xs d p (by omega), h p hp]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

theorem sync_seq_eq (s : SyncSlot) (fuel : Nat) : sync_seq s fuel = some (sq s) := rfl

namespace Refines

variable {slots : Array SyncSlot} {log : SyncLog} {m : Model}

theorem slots_len (h : Refines slots log m) : log.slots.toNat = slen m.recs := by
  have := congrArg List.length h.slots
  rw [flat_length, List.length_take, Array.length_toList] at this
  have := h.fits
  omega

theorem slot_at (h : Refines slots log m) (i : Nat) (hi : i < log.slots.toNat) :
    (flat log.base m.recs)[i]? = some (slots.getD i default) := by
  rw [← h.slots, List.getElem?_take_of_lt hi]
  exact toList_getElem? slots default i (by have := h.fits; omega)

/-- The slots of the `k`-th record of the log carry the number `base + k`. -/
theorem seq_at (h : Refines slots log m) (k i : Nat) (hk : k < m.recs.length)
    (h1 : slen (m.recs.take k) ≤ i) (h2 : i < slen (m.recs.take (k + 1))) :
    (sq (slots.getD i default)).toNat = m.base + k := by
  have hb := h.base
  have hc := h.covers
  have hn := h.bound
  obtain ⟨s, hs, hq⟩ := flat_seq m.recs log.base k i hk (by omega) h1 h2
  have hi : i < log.slots.toNat := by
    have := slen_take_le m.recs (k + 1)
    rw [h.slots_len]; omega
  rw [h.slot_at i hi] at hs
  cases hs
  rw [hq, hb]

end Refines

/-! ## `sync_room` -/

/-- The move loop of `sync_room`: the slots from `k` on move `drop` places
down. -/
theorem room_loop2 (log : SyncLog) (drop : UInt32) (fuel : Nat) :
    ∀ (items : Array SyncSlot) (k : UInt32), drop.toNat ≤ k.toNat → k.toNat ≤ log.slots.toNat →
    log.slots.toNat ≤ items.size → log.slots.toNat - k.toNat < fuel →
    ∃ out k', sync_room.loop2 items log drop k fuel = some (out, k') ∧ out.size = items.size ∧
      ∀ p, out.getD p default =
        if k.toNat - drop.toNat ≤ p ∧ p < log.slots.toNat - drop.toNat
        then items.getD (p + drop.toNat) default else items.getD p default := by
  induction fuel with
  | zero => intro items k _ _ _ hf; omega
  | succ fuel ih =>
    intro items k hg hi hc hf
    unfold sync_room.loop2
    by_cases hlt : k.toNat < log.slots.toNat
    · have hcd : decide (k < log.slots) = true := decide_eq_true (UInt32.lt_iff_toNat_lt.mpr hlt)
      simp only [hcd, ↓reduceIte]
      have hclt := log.slots.toNat_lt
      have hi1 := toNat_succ k (by omega)
      have hsub : (k - drop).toNat = k.toNat - drop.toNat :=
        UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr hg)
      obtain ⟨out, k', heq, hsz, hread⟩ := ih (items.setIfInBounds (k - drop).toNat (items.getD k.toNat default))
        (k + 1) (by omega) (by omega) (by rw [Array.size_setIfInBounds]; exact hc) (by omega)
      refine ⟨out, k', heq, by rw [hsz, Array.size_setIfInBounds], fun p => ?_⟩
      rw [hread p, hi1, hsub, getD_set, getD_set]
      by_cases hp : k.toNat + 1 - drop.toNat ≤ p ∧ p < log.slots.toNat - drop.toNat
      · rw [if_pos hp, if_neg (by omega), if_pos (by omega)]
      · rw [if_neg hp]
        by_cases hpi : p = k.toNat - drop.toNat
        · rw [if_pos ⟨hpi.symm, by omega⟩, if_pos (by omega)]
          congr 1; omega
        · rw [if_neg (by omega), if_neg (by omega)]
    · have hcd : decide (k < log.slots) = false :=
        decide_eq_false (fun h => hlt (UInt32.lt_iff_toNat_lt.mp h))
      simp only [hcd, Bool.false_eq_true, ↓reduceIte]
      refine ⟨items, k, rfl, rfl, fun p => ?_⟩
      rw [if_neg (by omega)]

/-- The scan loop of `sync_room`: from a position inside the `k`-th record
it stops at the end of that record. -/
theorem room_loop1 {slots : Array SyncSlot} {log : SyncLog} {m : Model} (h : Refines slots log m)
    (k : Nat) (hk : k < m.recs.length) (fuel : Nat) :
    ∀ d : UInt32, slen (m.recs.take k) < d.toNat → d.toNat ≤ slen (m.recs.take (k + 1)) →
    slen (m.recs.take (k + 1)) - d.toNat < fuel →
    ∃ d', sync_room.loop1 slots log d fuel = some d' ∧ d'.toNat = slen (m.recs.take (k + 1)) := by
  induction fuel with
  | zero => intro d _ _ hf; omega
  | succ fuel ih =>
    intro d h1 h2 hf
    unfold sync_room.loop1
    simp only [sync_seq_eq, Option.bind_eq_bind, Option.bind_some]
    have hS := h.slots_len
    have hle := slen_take_le m.recs (k + 1)
    have hd1 : (d - 1).toNat = d.toNat - 1 := by
      rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le]; show 1 ≤ d.toNat; omega)]; rfl
    have hprev : (sq (slots.getD (d - 1).toNat default)).toNat = m.base + k := by
      rw [hd1]; exact h.seq_at k _ hk (by omega) (by omega)
    by_cases hin : d.toNat < slen (m.recs.take (k + 1))
    · have hcur : (sq (slots.getD d.toNat default)).toNat = m.base + k :=
        h.seq_at k _ hk (by omega) hin
      have heq : sq (slots.getD d.toNat default) = sq (slots.getD (d - 1).toNat default) :=
        UInt64.toNat.inj (by rw [hcur, hprev])
      have hcd : decide (d < log.slots) = true :=
        decide_eq_true (UInt32.lt_iff_toNat_lt.mpr (by omega))
      rw [heq]
      simp only [hcd, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      have hclt := log.slots.toNat_lt
      have hd := toNat_succ d (by omega)
      exact ih (d + 1) (by omega) (by omega) (by omega)
    · have hdP : d.toNat = slen (m.recs.take (k + 1)) := by omega
      by_cases hend : d.toNat < log.slots.toNat
      · have hk1 : k + 1 < m.recs.length := by
          apply Classical.byContradiction
          intro hn
          rw [slen_take_all m.recs (k + 1) (by omega)] at hdP
          omega
        have hne := h.nonempty _ (List.getElem_mem hk1)
        have hcur : (sq (slots.getD d.toNat default)).toNat = m.base + (k + 1) :=
          h.seq_at (k + 1) _ hk1 (by omega) (by rw [slen_take_succ m.recs (k + 1) hk1]; omega)
        have hne' : (sq (slots.getD d.toNat default) == sq (slots.getD (d - 1).toNat default)) = false := by
          rw [beq_eq_false_iff_ne]
          intro he
          rw [he, hprev] at hcur
          omega
        simp only [hne', Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        exact ⟨d, rfl, hdP⟩
      · have hcd : decide (d < log.slots) = false :=
          decide_eq_false (fun hh => hend (UInt32.lt_iff_toNat_lt.mp hh))
        simp only [hcd, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact ⟨d, rfl, hdP⟩

theorem trim_zero (m : Model) : m.trim 0 = m := rfl

/-- **`sync_room` makes room by trimming.** On a log with the invariant,
for a record of `need` slots that the storage can hold, the result refines
the model after `k` `trim` steps, has room for the record, and `k` is the
least such number. -/
theorem sync_room_spec {slots : Array SyncSlot} {log : SyncLog} {m : Model} (h : Refines slots log m)
    (need : UInt32) (hneed : need.toNat ≤ slots.size) (fuel : Nat) (hf : slots.size + 2 ≤ fuel) :
    ∃ k room out, sync_room slots log need fuel = some (room, out) ∧ Refines out room (m.trim k) ∧
      k ≤ m.recs.length ∧ out.size = slots.size ∧ room.slots.toNat + need.toNat ≤ slots.size ∧
      room.next = log.next ∧ (k = 0 ∨ slots.size < slen (m.recs.drop (k - 1)) + need.toNat) := by
  have hN := size_toUInt32 slots h.size
  have hsub : (slots.size.toUInt32 - need).toNat = slots.size - need.toNat := by
    rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, hN]; exact hneed), hN]
  have hS := h.slots_len
  have hfit := h.fits
  unfold sync_room
  by_cases hc : log.slots.toNat ≤ slots.size - need.toNat
  · have hcd : decide (log.slots ≤ slots.size.toUInt32 - need) = true :=
      decide_eq_true (by rw [UInt32.le_iff_toNat_le, hsub]; exact hc)
    simp only [hcd, ↓reduceIte, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
    exact ⟨0, log, slots, rfl, h, Nat.zero_le _, rfl, by omega, rfl, Or.inl rfl⟩
  · have hcd : decide (log.slots ≤ slots.size.toUInt32 - need) = false :=
      decide_eq_false (by rw [UInt32.le_iff_toNat_le, hsub]; exact hc)
    simp only [hcd, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind, Option.pure_def]
    have hd0 : (log.slots - (slots.size.toUInt32 - need)).toNat = log.slots.toNat - (slots.size - need.toNat) := by
      rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, hsub]; omega), hsub]
    obtain ⟨k0, hk0, hp1, hp2⟩ := slen_locate m.recs (log.slots - (slots.size.toUInt32 - need)).toNat
      (by omega) (by omega)
    have hPle := slen_take_le m.recs (k0 + 1)
    obtain ⟨d1, hl1, hd1⟩ := room_loop1 h k0 hk0 fuel _ hp1 hp2 (by omega)
    obtain ⟨out, k', hl2, hsz, hread⟩ := room_loop2 log d1 fuel slots d1 (Nat.le_refl _) (by omega)
      hfit (by omega)
    rw [hl1]
    simp only [Option.bind_some, sync_seq_eq, hl2]
    -- the number of the first record kept
    have hfirst : ∃ first : UInt64, (if decide (d1 < log.slots) then some (sq (slots.getD d1.toNat default))
        else some log.next) = some first ∧ first.toNat = m.base + (k0 + 1) := by
      by_cases hlt : d1.toNat < log.slots.toNat
      · have hk1 : k0 + 1 < m.recs.length := by
          apply Classical.byContradiction
          intro hn
          rw [slen_take_all m.recs (k0 + 1) (by omega)] at hd1
          omega
        have hne := h.nonempty _ (List.getElem_mem hk1)
        rw [if_pos (decide_eq_true (UInt32.lt_iff_toNat_lt.mpr hlt))]
        exact ⟨_, rfl, h.seq_at (k0 + 1) _ hk1 (by omega) (by rw [slen_take_succ m.recs (k0 + 1) hk1]; omega)⟩
      · rw [if_neg (by rw [decide_eq_true_eq, UInt32.lt_iff_toNat_lt]; exact hlt)]
        refine ⟨_, rfl, ?_⟩
        have hall : k0 + 1 = m.recs.length := by
          apply Classical.byContradiction
          intro hn
          have hk1 : k0 + 1 < m.recs.length := by omega
          have hne := h.nonempty _ (List.getElem_mem hk1)
          have h1 := slen_take_succ m.recs (k0 + 1) hk1
          have h2 := slen_take_le m.recs (k0 + 1 + 1)
          omega
        have := h.covers
        rw [h.next]; omega
    obtain ⟨first, hfe, hfn⟩ := hfirst
    rw [hfe]
    simp only [Option.bind_some]
    have hds : (log.slots - d1).toNat = log.slots.toNat - d1.toNat :=
      UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le]; omega)
    have hsplit := slen_split m.recs (k0 + 1)
    refine ⟨k0 + 1, _, out, rfl, ?_, hk0, hsz, by show (log.slots - d1).toNat + _ ≤ _; omega, rfl, Or.inr ?_⟩
    · have hcov := h.covers
      have hbase : first = log.base + UInt64.ofNat (m.recs.take (k0 + 1)).length := by
        apply UInt64.toNat.inj
        have hb := h.base
        have hn := h.bound
        rw [hfn, UInt64.toNat_add, UInt64.toNat_ofNat', List.length_take, Nat.min_eq_left hk0, hb]
        rw [Nat.mod_eq_of_lt (a := k0 + 1) (by omega), Nat.mod_eq_of_lt (by omega)]
      refine ⟨by rw [hsz]; exact h.size, by rw [hsz]; show (log.slots - d1).toNat ≤ _; omega, h.next,
        hfn, by show m.base + (k0 + 1) + (m.recs.drop (k0 + 1)).length = m.next; simp; omega, h.bound,
        fun r hr => h.nonempty r (List.mem_of_mem_drop hr), fun r hr => h.ok r (List.mem_of_mem_drop hr), ?_⟩
      show out.toList.take (log.slots - d1).toNat = flat first (m.recs.drop (k0 + 1))
      apply take_eq_of_getD out default _ (by rw [hsz]; omega)
      · rw [flat_length]; omega
      · intro p hp
        rw [hread p, if_pos (by omega), hbase]
        have hsl := h.slot_at (p + d1.toNat) (by omega)
        rw [← List.take_append_drop (k0 + 1) m.recs, flat_append,
          List.getElem?_append_right (by rw [flat_length]; omega), flat_length] at hsl
        rw [← hsl]
        congr 1; omega
    · show slots.size < slen (m.recs.drop (k0 + 1 - 1)) + need.toNat
      have := slen_split m.recs k0
      rw [Nat.add_sub_cancel]
      omega

/-! ## `sync_delta_ok` -/

/-- The record a `_delta` mutator's result denotes: its new entry, and the
first `delta.dead` entries of the buffer of removed entries. -/
def recOf (delta : Delta) (dead : Array Dotted) : Rec :=
  ⟨if delta.has_live then some delta.live else none, dead.toList.take delta.dead.toNat⟩

theorem dot_seq_eq (d : UInt64) (fuel : Nat) : dot_seq d fuel = some (dseq d) := rfl

theorem dotted_less_eq (x y : Dotted) (fuel : Nat) : dotted_less x y fuel = some (dless x y) := rfl

theorem take_drop_cons {α : Type} (xs : Array α) (d : α) (n i : Nat) (hi : i < n) (hn : n ≤ xs.size) :
    (xs.toList.take n).drop i = xs.getD i d :: (xs.toList.take n).drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (by simp; omega)]
  congr 1
  rw [List.getElem_take, getD_getElem xs i d (by omega)]
  simp

theorem delta_ok_loop (delta : Delta) (dead : Array Dotted) (hD : delta.dead.toNat ≤ dead.size) (fuel : Nat) :
    ∀ (ok : Bool) (i : UInt32), i.toNat ≤ delta.dead.toNat → delta.dead.toNat - i.toNat < fuel →
    ∃ i', sync_delta_ok.loop1 delta dead ok i fuel =
      some (ok && okDead (if i.toNat = 0 then none else some (dead.getD (i.toNat - 1) default))
        ((dead.toList.take delta.dead.toNat).drop i.toNat), i') := by
  induction fuel with
  | zero => intro ok i _ hf; omega
  | succ fuel ih =>
    intro ok i hi hf
    unfold sync_delta_ok.loop1
    cases ok with
    | false => exact ⟨i, by simp⟩
    | true =>
      by_cases hlt : i.toNat < delta.dead.toNat
      · have hcd : decide (i < delta.dead) = true := decide_eq_true (UInt32.lt_iff_toNat_lt.mpr hlt)
        have hclt := delta.dead.toNat_lt
        have hi1 := toNat_succ i (by omega)
        simp only [hcd, Bool.and_self, ↓reduceIte, dot_seq_eq, dotted_less_eq, Option.bind_eq_bind,
          Option.bind_some]
        obtain ⟨i', hih⟩ := ih (dseq (dead.getD i.toNat default).dot != 0 && (i == 0 ||
          dless (dead.getD (i - 1).toNat default) (dead.getD i.toNat default))) (i + 1) (by omega) (by omega)
        refine ⟨i', ?_⟩
        rw [hih, hi1, take_drop_cons dead default _ _ hlt hD]
        simp only [okDead, Nat.add_sub_cancel, Bool.true_and, if_neg (Nat.succ_ne_zero _)]
        congr 2
        by_cases h0 : i.toNat = 0
        · have : i = 0 := UInt32.toNat.inj h0
          subst this
          simp
        · have hne : (i == 0) = false := by
            rw [beq_eq_false_iff_ne]; intro he; rw [he] at h0; exact h0 rfl
          have hd1 : (i - 1).toNat = i.toNat - 1 := by
            rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le]; show 1 ≤ i.toNat; omega)]; rfl
          simp [hne, h0, hd1]
      · have hcd : decide (i < delta.dead) = false :=
          decide_eq_false (fun hh => hlt (UInt32.lt_iff_toNat_lt.mp hh))
        simp only [hcd, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        refine ⟨i, ?_⟩
        rw [List.drop_eq_nil_of_le (by simp; omega)]
        simp [okDead]

/-- **`sync_delta_ok` decides `Rec.ok`** of the record the delta denotes. -/
theorem sync_delta_ok_spec (delta : Delta) (dead : Array Dotted) (hD : delta.dead.toNat ≤ dead.size)
    (fuel : Nat) (hf : dead.size + 1 ≤ fuel) :
    sync_delta_ok delta dead fuel = some (recOf delta dead).ok := by
  unfold sync_delta_ok
  obtain ⟨i', h⟩ := delta_ok_loop delta dead hD fuel (!delta.has_live || dseq delta.live.dot != 0) 0
    (Nat.zero_le _) (by show delta.dead.toNat - 0 < fuel; omega)
  simp only [dot_seq_eq, Option.bind_eq_bind, Option.bind_some, h]
  show some _ = some _
  congr 1
  simp only [Rec.ok, recOf]
  cases delta.has_live <;> simp

/-! ## `sync_record` -/

/-- The store loop of `sync_record`: the removed entries from `i` on go to
the slots from `at_` on, under the number `log.next`. -/
theorem record_loop1 (log : SyncLog) (delta : Delta) (dead : Array Dotted) (fuel : Nat) :
    ∀ (items : Array SyncSlot) (at_ i : UInt32), i.toNat ≤ delta.dead.toNat →
    at_.toNat + (delta.dead.toNat - i.toNat) ≤ items.size → items.size < 2 ^ 32 →
    delta.dead.toNat - i.toNat < fuel →
    ∃ out at' i', sync_record.loop1 items log delta dead at_ i fuel = some (out, at', i') ∧
      out.size = items.size ∧ at'.toNat = at_.toNat + (delta.dead.toNat - i.toNat) ∧
      ∀ p, out.getD p default =
        if at_.toNat ≤ p ∧ p < at_.toNat + (delta.dead.toNat - i.toNat)
        then deadSlot log.next (dead.getD (p - at_.toNat + i.toNat) default) else items.getD p default := by
  induction fuel with
  | zero => intro items at_ i _ _ _ hf; omega
  | succ fuel ih =>
    intro items at_ i hi hroom hs hf
    unfold sync_record.loop1
    by_cases hlt : i.toNat < delta.dead.toNat
    · have hcd : decide (i < delta.dead) = true := decide_eq_true (UInt32.lt_iff_toNat_lt.mpr hlt)
      simp only [hcd, ↓reduceIte]
      have hclt := delta.dead.toNat_lt
      have hi1 := toNat_succ i (by omega)
      have ha1 := toNat_succ at_ (by omega)
      obtain ⟨out, at', i', heq, hsz, hat, hread⟩ := ih
        (items.setIfInBounds at_.toNat ⟨log.next, (dead.getD i.toNat default).key, (dead.getD i.toNat default).dot⟩)
        (at_ + 1) (i + 1) (by omega) (by rw [Array.size_setIfInBounds]; omega)
        (by rw [Array.size_setIfInBounds]; exact hs) (by omega)
      refine ⟨out, at', i', heq, by rw [hsz, Array.size_setIfInBounds], by omega, fun p => ?_⟩
      rw [hread p, ha1, hi1, getD_set]
      by_cases hp : at_.toNat + 1 ≤ p ∧ p < at_.toNat + 1 + (delta.dead.toNat - (i.toNat + 1))
      · rw [if_pos hp, if_pos (by omega)]
        congr 2; omega
      · rw [if_neg hp]
        by_cases hpa : at_.toNat = p
        · rw [if_pos ⟨hpa, by omega⟩, if_pos (by omega)]
          subst hpa
          simp [deadSlot]
        · rw [if_neg (by omega), if_neg (by omega)]
    · have hcd : decide (i < delta.dead) = false :=
        decide_eq_false (fun hh => hlt (UInt32.lt_iff_toNat_lt.mp hh))
      simp only [hcd, Bool.false_eq_true, ↓reduceIte]
      refine ⟨items, at_, i, rfl, rfl, by omega, fun p => ?_⟩
      rw [if_neg (by omega)]

theorem recOf_size (delta : Delta) (dead : Array Dotted) (hD : delta.dead.toNat ≤ dead.size) :
    (recOf delta dead).size = (if delta.has_live then 1 else 0) + delta.dead.toNat := by
  simp only [Rec.size, recOf, List.length_take, Array.length_toList, Nat.min_eq_left hD]
  cases delta.has_live <;> simp

/-- The slots of the record a delta denotes, by position. -/
theorem slotsOf_recOf (n : UInt64) (delta : Delta) (dead : Array Dotted) (hD : delta.dead.toNat ≤ dead.size)
    (q : Nat) (hq : q < (recOf delta dead).size) :
    (slotsOf n (recOf delta dead))[q]? = some (if delta.has_live then
      (if q = 0 then liveSlot n delta.live else deadSlot n (dead.getD (q - 1) default))
      else deadSlot n (dead.getD q default)) := by
  rw [recOf_size delta dead hD] at hq
  have hmap : ∀ j, j < delta.dead.toNat →
      ((dead.toList.take delta.dead.toNat).map (deadSlot n))[j]? = some (deadSlot n (dead.getD j default)) := by
    intro j hj
    rw [List.getElem?_map, List.getElem?_take_of_lt hj, toList_getElem? dead default j (by omega)]; rfl
  simp only [slotsOf, recOf]
  cases hl : delta.has_live with
  | false =>
    rw [hl] at hq
    simp only [Bool.false_eq_true, ↓reduceIte, Option.toList_none, List.map_nil, List.nil_append]
    exact hmap q (by simpa using hq)
  | true =>
    rw [hl] at hq
    simp only [↓reduceIte, Option.toList_some, List.map_cons, List.map_nil, List.singleton_append]
    cases q with
    | zero => simp
    | succ q =>
      simp only [List.getElem?_cons_succ, Nat.add_sub_cancel, if_neg (Nat.succ_ne_zero q)]
      exact hmap q (by simp at hq; omega)

variable {slots : Array SyncSlot} {log : SyncLog} {m : Model}

theorem shape_ok (h : Refines slots log m) (delta : Delta) (dead : Array Dotted) (hd : dead.size < 2 ^ 32)
    (hD : delta.dead.toNat ≤ dead.size) :
    (decide (log.slots > slots.size.toUInt32) || decide (delta.dead > dead.size.toUInt32)) = false := by
  have h1 : ¬ log.slots > slots.size.toUInt32 := by
    show ¬ slots.size.toUInt32 < log.slots
    rw [UInt32.lt_iff_toNat_lt, size_toUInt32 slots h.size]; have := h.fits; omega
  have h2 : ¬ delta.dead > dead.size.toUInt32 := by
    show ¬ dead.size.toUInt32 < delta.dead
    rw [UInt32.lt_iff_toNat_lt, size_toUInt32 dead hd]; omega
  simp [h1, h2]

/-- **A buffer shorter than the delta's removed count is refused**, and
nothing is written. -/
theorem sync_record_shape (slots : Array SyncSlot) (log : SyncLog) (delta : Delta) (dead : Array Dotted)
    (hd : dead.size < 2 ^ 32) (hD : dead.size < delta.dead.toNat) (fuel : Nat) :
    sync_record slots log delta dead fuel = some (.Err .ShapeMismatch, slots) := by
  have h2 : delta.dead > dead.size.toUInt32 := by
    show dead.size.toUInt32 < delta.dead
    rw [UInt32.lt_iff_toNat_lt, size_toUInt32 dead hd]; exact hD
  unfold sync_record
  simp [h2]

theorem noop_iff (delta : Delta) (dead : Array Dotted) (hD : delta.dead.toNat ≤ dead.size) :
    (!delta.has_live && delta.dead == 0) = decide ((recOf delta dead).size = 0) := by
  rw [recOf_size delta dead hD]
  cases delta.has_live with
  | true => simp
  | false =>
    simp only [Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    by_cases h0 : delta.dead.toNat = 0
    · have : delta.dead = 0 := UInt32.toNat.inj h0
      simp [this]
    · have : delta.dead ≠ 0 := fun he => h0 (by rw [he]; rfl)
      simp [this, h0]

/-- **A delta that changed nothing is not numbered**: the log is returned
and nothing is written (the TLA+ `Op` with `Join(X, d) = X`). -/
theorem sync_record_noop (h : Refines slots log m) (delta : Delta) (dead : Array Dotted)
    (hd : dead.size < 2 ^ 32) (hD : delta.dead.toNat ≤ dead.size) (h0 : (recOf delta dead).size = 0)
    (fuel : Nat) : sync_record slots log delta dead fuel = some (.Ok log, slots) := by
  unfold sync_record
  simp [shape_ok h delta dead hd hD, noop_iff delta dead hD, h0]

theorem next_lt_iff (h : Refines slots log m) :
    decide (log.next ≥ SYNC_SEQ_MAX) = decide (m.next = 2 ^ 63 - 1) := by
  have hn := h.next
  have hb := h.bound
  have : (log.next ≥ SYNC_SEQ_MAX) ↔ m.next = 2 ^ 63 - 1 := by
    show SYNC_SEQ_MAX ≤ log.next ↔ _
    rw [UInt64.le_iff_toNat_le, hn]
    show 2 ^ 63 - 1 ≤ m.next ↔ _
    omega
  simp [this]

/-- **An exhausted sequence number is refused**, and nothing is written. -/
theorem sync_record_overflow (h : Refines slots log m) (delta : Delta) (dead : Array Dotted)
    (hd : dead.size < 2 ^ 32) (hD : delta.dead.toNat ≤ dead.size) (h0 : 0 < (recOf delta dead).size)
    (hmax : m.next = 2 ^ 63 - 1) (fuel : Nat) :
    sync_record slots log delta dead fuel = some (.Err .Overflow, slots) := by
  unfold sync_record
  have hne : ¬ (recOf delta dead).size = 0 := by omega
  simp [shape_ok h delta dead hd hD, noop_iff delta dead hD, hne, next_lt_iff h, hmax]

/-- **A delta no mutator produces is refused** (a zero dot, removed entries
out of order), and nothing is written. -/
theorem sync_record_invalid (h : Refines slots log m) (delta : Delta) (dead : Array Dotted)
    (hd : dead.size < 2 ^ 32) (hD : delta.dead.toNat ≤ dead.size) (h0 : 0 < (recOf delta dead).size)
    (hmax : m.next < 2 ^ 63 - 1) (hbad : (recOf delta dead).ok = false) (fuel : Nat)
    (hf : dead.size + 1 ≤ fuel) :
    sync_record slots log delta dead fuel = some (.Err .Invalid, slots) := by
  unfold sync_record
  have hne : ¬ (recOf delta dead).size = 0 := by omega
  have hmax' : ¬ m.next = 2 ^ 63 - 1 := by omega
  simp [shape_ok h delta dead hd hD, noop_iff delta dead hD, hne, next_lt_iff h, hmax',
    sync_delta_ok_spec delta dead hD fuel hf, hbad]

theorem trim_record (m : Model) (r : Rec) (k : Nat) (hk : k ≤ m.recs.length) :
    (m.record r).trim k = ⟨m.next + 1, m.base + k, m.recs.drop k ++ [r]⟩ := by
  simp only [Model.trim, Model.record, List.drop_append_of_le_length hk]

/-- **`sync_record` denotes `record`, then the least `trim` that fits.**
On a log with the invariant, a delta that changed the state, is one the
mutators produce, and has a sequence number left, is logged as the change
`next`: the result refines the model after `record` and `k` `trim` steps
and so has the invariant; what is left fits the storage; and `k` is the
least number for which it does. With `k` one more than the number of
records the delta itself does not fit and the log is cut. -/
theorem sync_record_ok (h : Refines slots log m) (delta : Delta) (dead : Array Dotted)
    (hd : dead.size < 2 ^ 32) (hD : delta.dead.toNat ≤ dead.size) (h0 : 0 < (recOf delta dead).size)
    (hmax : m.next < 2 ^ 63 - 1) (hok : (recOf delta dead).ok = true) (fuel : Nat)
    (hf : slots.size + dead.size + 2 ≤ fuel) :
    ∃ k log' out, sync_record slots log delta dead fuel = some (.Ok log', out) ∧
      Refines out log' ((m.record (recOf delta dead)).trim k) ∧ k ≤ m.recs.length + 1 ∧
      out.size = slots.size ∧ slen ((m.recs ++ [recOf delta dead]).drop k) ≤ slots.size ∧
      (k = 0 ∨ slots.size < slen ((m.recs ++ [recOf delta dead]).drop (k - 1))) := by
  have hne : ¬ (recOf delta dead).size = 0 := by omega
  have hmax' : ¬ m.next = 2 ^ 63 - 1 := by omega
  have hsize := recOf_size delta dead hD
  have hN := size_toUInt32 slots h.size
  have hdlt := delta.dead.toNat_lt
  have hneed : (delta.dead.toUInt64 + (if delta.has_live then (1 : UInt64) else 0)).toNat =
      (recOf delta dead).size := by
    rw [hsize, UInt64.toNat_add, UInt32.toNat_toUInt64]
    cases delta.has_live
    · simp only [Bool.false_eq_true, ↓reduceIte]
      show (delta.dead.toNat + 0) % 2 ^ 64 = _
      omega
    · simp only [↓reduceIte]
      show (delta.dead.toNat + 1) % 2 ^ 64 = _
      omega
  have hNN : slots.size.toUInt32.toUInt64.toNat = slots.size := by rw [UInt32.toNat_toUInt64, hN]
  have hnext1 : (log.next + 1).toNat = m.next + 1 := by
    rw [toNat_succ64 log.next (by rw [h.next]; omega), h.next]
  have hcov := h.covers
  unfold sync_record
  simp only [shape_ok h delta dead hd hD, noop_iff delta dead hD, hne, next_lt_iff h, hmax',
    sync_delta_ok_spec delta dead hD fuel (by omega), hok, Bool.false_eq_true, ↓reduceIte, decide_false,
    Bool.not_true, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  by_cases hbig : slots.size < (recOf delta dead).size
  · -- the delta alone does not fit: the log is cut
    have hcd : decide (delta.dead.toUInt64 + (if delta.has_live then (1 : UInt64) else 0) >
        slots.size.toUInt32.toUInt64) = true :=
      decide_eq_true (by
        show slots.size.toUInt32.toUInt64 < _
        rw [UInt64.lt_iff_toNat_lt, hneed, hNN]; exact hbig)
    simp only [hcd, ↓reduceIte, Option.bind_some]
    refine ⟨m.recs.length + 1, _, slots, rfl, ?_, Nat.le_refl _, rfl, ?_, Or.inr ?_⟩
    · refine ⟨h.size, Nat.zero_le _, hnext1, by rw [hnext1]; show _ = m.base + (m.recs.length + 1); omega,
        by show m.base + (m.recs.length + 1) + ((m.recs ++ [recOf delta dead]).drop (m.recs.length + 1)).length
            = m.next + 1; simp; omega,
        by show m.next + 1 ≤ _; omega, ?_, ?_, ?_⟩
      · intro r hr
        have : (m.recs ++ [recOf delta dead]).drop (m.recs.length + 1) = [] :=
          List.drop_eq_nil_of_le (by simp)
        simp [Model.trim, Model.record, this] at hr
      · intro r hr
        have : (m.recs ++ [recOf delta dead]).drop (m.recs.length + 1) = [] :=
          List.drop_eq_nil_of_le (by simp)
        simp [Model.trim, Model.record, this] at hr
      · have : (m.recs ++ [recOf delta dead]).drop (m.recs.length + 1) = [] :=
          List.drop_eq_nil_of_le (by simp)
        simp [Model.trim, Model.record, this, flat]
    · rw [List.drop_eq_nil_of_le (by simp)]; simp [slen]
    · rw [Nat.add_sub_cancel, List.drop_left]; simp [slen]; exact hbig
  · have hcd : decide (delta.dead.toUInt64 + (if delta.has_live then (1 : UInt64) else 0) >
        slots.size.toUInt32.toUInt64) = false :=
      decide_eq_false (by
        show ¬ slots.size.toUInt32.toUInt64 < _
        rw [UInt64.lt_iff_toNat_lt, hneed, hNN]; exact hbig)
    simp only [hcd, Bool.false_eq_true, ↓reduceIte]
    have hneed32 : (delta.dead.toUInt64 + (if delta.has_live then (1 : UInt64) else 0)).toUInt32.toNat =
        (recOf delta dead).size := by
      rw [UInt64.toNat_toUInt32, hneed]
      have := h.size
      exact Nat.mod_eq_of_lt (by omega)
    obtain ⟨k, room, out1, hroom, href, hk, hsz1, hfit, hrn, hmin⟩ := sync_room_spec h
      (delta.dead.toUInt64 + (if delta.has_live then (1 : UInt64) else 0)).toUInt32
      (by rw [hneed32]; omega) fuel (by omega)
    rw [hneed32] at hfit hmin
    rw [hroom]
    simp only [Option.bind_some]
    have hs1 : out1.size < 2 ^ 32 := by rw [hsz1]; exact h.size
    have hrl := href.slots_len
    have hrb : room.base.toNat = m.base + k := href.base
    -- the slot of the new entry, when there is one
    obtain ⟨out2, at2, hpre, hsz2, hat2, hread2⟩ : ∃ (out2 : Array SyncSlot) (at2 : UInt32),
        (if delta.has_live = true then
          some (out1.setIfInBounds room.slots.toNat ⟨log.next ||| SYNC_LIVE, delta.live.key, delta.live.dot⟩,
            room.slots + 1)
        else some (out1, room.slots)) = some (out2, at2) ∧ out2.size = out1.size ∧
        at2.toNat = room.slots.toNat + (if delta.has_live then 1 else 0) ∧
        ∀ p, out2.getD p default = if delta.has_live = true ∧ p = room.slots.toNat then
          liveSlot log.next delta.live else out1.getD p default := by
      cases hl : delta.has_live with
      | false => exact ⟨out1, room.slots, by simp, rfl, by simp, fun p => by simp⟩
      | true =>
        rw [hl] at hsize
        have hsz := h.size
        refine ⟨out1.setIfInBounds room.slots.toNat ⟨log.next ||| SYNC_LIVE, delta.live.key, delta.live.dot⟩,
          room.slots + 1, by simp, by rw [Array.size_setIfInBounds], ?_, fun p => ?_⟩
        · rw [toNat_succ room.slots (by omega)]; simp
        · rw [getD_set]
          by_cases hp : p = room.slots.toNat
          · rw [if_pos ⟨hp.symm, by omega⟩, if_pos ⟨rfl, hp⟩]; rfl
          · rw [if_neg (by omega), if_neg (by omega)]
    rw [hpre]
    simp only [Option.bind_some]
    have hlive : (if delta.has_live then 1 else 0) + delta.dead.toNat = (recOf delta dead).size := hsize.symm
    obtain ⟨out3, at3, i3, hl3, hsz3, hat3, hread3⟩ := record_loop1 log delta dead fuel out2 at2 0
      (Nat.zero_le _) (by rw [hsz2, hsz1, hat2]; show _ + (delta.dead.toNat - 0) ≤ _; omega)
      (by rw [hsz2]; exact hs1) (by show delta.dead.toNat - 0 < fuel; omega)
    rw [hl3]
    simp only [Option.bind_some]
    have h00 : (0 : UInt32).toNat = 0 := rfl
    simp only [h00, Nat.sub_zero, Nat.add_zero] at hat3 hread3
    have hat2' : room.slots.toNat ≤ at2.toNat := by omega
    have hat3' : at3.toNat = room.slots.toNat + (recOf delta dead).size := by
      rw [hat3, hat2]; omega
    refine ⟨k, _, out3, rfl, ?_, by omega, by rw [hsz3, hsz2, hsz1], ?_, ?_⟩
    · rw [trim_record m _ k hk]
      refine ⟨by rw [hsz3, hsz2]; exact hs1, by rw [hsz3, hsz2, hsz1]; show at3.toNat ≤ _; omega, hnext1,
        hrb, by show m.base + k + (m.recs.drop k ++ [recOf delta dead]).length = m.next + 1; simp; omega,
        by show m.next + 1 ≤ _; omega, ?_, ?_, ?_⟩
      · intro r hr
        rcases List.mem_append.mp hr with hr | hr
        · exact h.nonempty r (List.mem_of_mem_drop hr)
        · rw [List.mem_singleton.mp hr]; exact h0
      · intro r hr
        rcases List.mem_append.mp hr with hr | hr
        · exact h.ok r (List.mem_of_mem_drop hr)
        · rw [List.mem_singleton.mp hr]; exact hok
      · show out3.toList.take at3.toNat = flat room.base (m.recs.drop k ++ [recOf delta dead])
        have hnum : room.base + UInt64.ofNat (m.recs.drop k).length = log.next := by
          apply UInt64.toNat.inj
          have hb := h.bound
          rw [UInt64.toNat_add, UInt64.toNat_ofNat', hrb, List.length_drop, h.next,
            Nat.mod_eq_of_lt (a := m.recs.length - k) (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
        rw [flat_append, hnum]
        have hflen : (flat room.base (m.recs.drop k)).length = room.slots.toNat := by
          rw [flat_length]; exact hrl.symm
        apply take_eq_of_getD out3 default _ (by rw [hsz3, hsz2, hsz1]; omega)
        · rw [List.length_append, hflen, hat3']; simp [flat, slotsOf_length]
        · intro p hp
          rw [hread3 p, hread2]
          by_cases hlow : p < room.slots.toNat
          · rw [if_neg (show ¬ (at2.toNat ≤ p ∧ p < at2.toNat + delta.dead.toNat) by omega),
              if_neg (show ¬ (delta.has_live = true ∧ p = room.slots.toNat) by omega),
              List.getElem?_append_left (by omega)]
            exact href.slot_at p hlow
          · rw [List.getElem?_append_right (by omega), hflen]
            simp only [flat, List.append_nil]
            rw [slotsOf_recOf log.next delta dead hD _ (by omega)]
            congr 1
            cases hl : delta.has_live with
            | false =>
              have hat2n : at2.toNat = room.slots.toNat := by rw [hat2, hl]; rfl
              simp only [Bool.false_eq_true, ↓reduceIte, false_and]
              rw [if_pos (show at2.toNat ≤ p ∧ p < at2.toNat + delta.dead.toNat by omega)]
              congr 2; omega
            | true =>
              have hat2n : at2.toNat = room.slots.toNat + 1 := by rw [hat2, hl]; rfl
              simp only [↓reduceIte, true_and]
              by_cases hp0 : p = room.slots.toNat
              · rw [if_neg (show ¬ (at2.toNat ≤ p ∧ p < at2.toNat + delta.dead.toNat) by omega), if_pos hp0,
                  if_pos (show p - room.slots.toNat = 0 by omega)]
              · rw [if_pos (show at2.toNat ≤ p ∧ p < at2.toNat + delta.dead.toNat by omega),
                  if_neg (show ¬ p - room.slots.toNat = 0 by omega)]
                congr 2; omega
    · rw [List.drop_append_of_le_length hk, slen_append]
      have := href.slots_len
      simp only [Model.trim] at this
      simp [slen]; omega
    · rcases hmin with hmin | hmin
      · exact Or.inl hmin
      · refine Or.inr ?_
        rw [List.drop_append_of_le_length (by omega), slen_append]
        simp [slen]; omega

/-! ## `sync_open` -/

/-- **`sync_open` establishes the invariant**: over any storage a `u32`
can address, for a sequence number within `2^63 - 1`, the log refines the
model's `start`. The bound on `next` is not checked by the code. -/
theorem sync_open_refines (slots : Array SyncSlot) (hs : slots.size < 2 ^ 32) (next : UInt64)
    (hn : next.toNat ≤ 2 ^ 63 - 1) (fuel : Nat) :
    ∃ log, sync_open next fuel = some log ∧ Refines slots log (Model.start next.toNat) :=
  ⟨⟨next, next, 0⟩, rfl, hs, Nat.zero_le _, rfl, rfl, rfl, hn, fun _ hr => by simp [Model.start] at hr,
    fun _ hr => by simp [Model.start] at hr, rfl⟩

/-- The records of a log with the invariant are numbered without a gap
(`LogCovers` of `CausalSync.tla`), and the slots in use are theirs. -/
theorem Refines.covers_slots (h : Refines slots log m) :
    log.base.toNat + m.recs.length = log.next.toNat ∧ log.slots.toNat = slen m.recs :=
  ⟨by rw [h.base, h.next]; exact h.covers, h.slots_len⟩

/-! ## `sync_collect` -/

/-- The least of `n` and the counters `as`. -/
def lowOf (n : Nat) (as : List UInt64) : Nat := as.foldl (fun a x => min a x.toNat) n

theorem lowOf_le (as : List UInt64) : ∀ n, lowOf n as ≤ n := by
  induction as with
  | nil => intro n; exact Nat.le_refl _
  | cons x as ih => intro n; exact Nat.le_trans (ih _) (Nat.min_le_left _ _)

theorem lowOf_le_mem (as : List UInt64) : ∀ n x, x ∈ as → lowOf n as ≤ x.toNat := by
  induction as with
  | nil => intro n x hx; simp at hx
  | cons y as ih =>
    intro n x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.le_trans (lowOf_le as _) (Nat.min_le_right _ _)
    · exact ih _ x hx

/-- The least is attained: it is `n` or one of the counters. -/
theorem lowOf_attained (as : List UInt64) : ∀ n, lowOf n as = n ∨ ∃ x ∈ as, lowOf n as = x.toNat := by
  induction as with
  | nil => intro n; exact Or.inl rfl
  | cons y as ih =>
    intro n
    rcases ih (min n y.toNat) with h | ⟨x, hx, h⟩
    · by_cases hny : n ≤ y.toNat
      · exact Or.inl (by show lowOf (min n y.toNat) as = n; rw [h]; exact Nat.min_eq_left hny)
      · exact Or.inr ⟨y, List.mem_cons_self, by
          show lowOf (min n y.toNat) as = y.toNat; rw [h]; exact Nat.min_eq_right (by omega)⟩
    · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, h⟩

/-- The first loop of `sync_collect` folds `min_merge` over the counters. -/
theorem collect_loop1 (acked : Array UInt64) (ha : acked.size < 2 ^ 32) (fuel : Nat) :
    ∀ (low : UInt64) (i : UInt32), i.toNat ≤ acked.size → acked.size - i.toNat < fuel →
    ∃ low' i', sync_collect.loop1 acked low i fuel = some (low', i') ∧
      low'.toNat = lowOf low.toNat (acked.toList.drop i.toNat) := by
  induction fuel with
  | zero => intro low i _ hf; omega
  | succ fuel ih =>
    intro low i hi hf
    unfold sync_collect.loop1
    have hN := size_toUInt32 acked ha
    by_cases hlt : i.toNat < acked.size
    · have hcd : decide (i < acked.size.toUInt32) = true :=
        decide_eq_true (by rw [UInt32.lt_iff_toNat_lt, hN]; exact hlt)
      have hi1 := toNat_succ i (by omega)
      simp only [hcd, ↓reduceIte, min_merge, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
      obtain ⟨low', i', heq, hlow⟩ := ih (if decide (acked.getD i.toNat 0 < low) then acked.getD i.toNat 0 else low)
        (i + 1) (by omega) (by omega)
      refine ⟨low', i', heq, ?_⟩
      rw [hlow, hi1, drop_cons_getD acked i.toNat 0 hlt]
      show _ = lowOf (min low.toNat (acked.getD i.toNat 0).toNat) _
      congr 1
      by_cases hc : acked.getD i.toNat 0 < low
      · rw [if_pos (decide_eq_true hc)]
        rw [UInt64.lt_iff_toNat_lt] at hc
        exact (Nat.min_eq_right (by omega)).symm
      · rw [if_neg (by rw [decide_eq_true_eq]; exact hc)]
        rw [UInt64.lt_iff_toNat_lt] at hc
        exact (Nat.min_eq_left (by omega)).symm
    · have hcd : decide (i < acked.size.toUInt32) = false :=
        decide_eq_false (by rw [UInt32.lt_iff_toNat_lt, hN]; exact hlt)
      simp only [hcd, Bool.false_eq_true, ↓reduceIte]
      refine ⟨low, i, rfl, ?_⟩
      rw [drop_size acked i.toNat (by omega)]; rfl

/-- The scan loop of `sync_collect` stops at the first slot of the record
numbered `low`. -/
theorem collect_loop2 (h : Refines slots log m) (low : UInt64) (K : Nat) (hK : K ≤ m.recs.length)
    (hlow : low.toNat = m.base + K) (fuel : Nat) :
    ∀ d : UInt32, d.toNat ≤ slen (m.recs.take K) → slen (m.recs.take K) - d.toNat < fuel →
    ∃ d', sync_collect.loop2 slots log low d fuel = some d' ∧ d'.toNat = slen (m.recs.take K) := by
  induction fuel with
  | zero => intro d _ hf; omega
  | succ fuel ih =>
    intro d h1 hf
    unfold sync_collect.loop2
    simp only [sync_seq_eq, Option.bind_eq_bind, Option.bind_some]
    have hS := h.slots_len
    have hle := slen_take_le m.recs K
    by_cases hin : d.toNat < slen (m.recs.take K)
    · obtain ⟨j, hj, hj1, hj2⟩ := slen_locate m.recs (d.toNat + 1) (by omega) (by omega)
      have hjK : j < K := by
        apply Classical.byContradiction
        intro hn
        have := slen_take_mono m.recs K j (by omega)
        omega
      have hcur := h.seq_at j d.toNat hj (by omega) (by omega)
      have hcd : decide (d < log.slots) = true := decide_eq_true (UInt32.lt_iff_toNat_lt.mpr (by omega))
      have hcl : decide (sq (slots.getD d.toNat default) < low) = true :=
        decide_eq_true (by rw [UInt64.lt_iff_toNat_lt, hcur, hlow]; omega)
      simp only [hcd, hcl, Bool.and_self, ↓reduceIte]
      have hclt := log.slots.toNat_lt
      have hd := toNat_succ d (by omega)
      exact ih (d + 1) (by omega) (by omega)
    · have hdP : d.toNat = slen (m.recs.take K) := by omega
      by_cases hend : d.toNat < log.slots.toNat
      · have hk1 : K < m.recs.length := by
          apply Classical.byContradiction
          intro hn
          rw [slen_take_all m.recs K (by omega)] at hdP
          omega
        have hne := h.nonempty _ (List.getElem_mem hk1)
        have hcur := h.seq_at K d.toNat hk1 (by omega) (by rw [slen_take_succ m.recs K hk1]; omega)
        have hcl : decide (sq (slots.getD d.toNat default) < low) = false :=
          decide_eq_false (by rw [UInt64.lt_iff_toNat_lt, hcur, hlow]; omega)
        simp only [hcl, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        exact ⟨d, rfl, hdP⟩
      · have hcd : decide (d < log.slots) = false :=
          decide_eq_false (fun hh => hend (UInt32.lt_iff_toNat_lt.mp hh))
        simp only [hcd, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact ⟨d, rfl, hdP⟩

/-- The move loop of `sync_collect` (the loop of `sync_room`). -/
theorem collect_loop3 (log : SyncLog) (drop : UInt32) (fuel : Nat) :
    ∀ (items : Array SyncSlot) (k : UInt32), drop.toNat ≤ k.toNat → k.toNat ≤ log.slots.toNat →
    log.slots.toNat ≤ items.size → log.slots.toNat - k.toNat < fuel →
    ∃ out k', sync_collect.loop3 items log drop k fuel = some (out, k') ∧ out.size = items.size ∧
      ∀ p, out.getD p default =
        if k.toNat - drop.toNat ≤ p ∧ p < log.slots.toNat - drop.toNat
        then items.getD (p + drop.toNat) default else items.getD p default := by
  induction fuel with
  | zero => intro items k _ _ _ hf; omega
  | succ fuel ih =>
    intro items k hg hi hc hf
    unfold sync_collect.loop3
    by_cases hlt : k.toNat < log.slots.toNat
    · have hcd : decide (k < log.slots) = true := decide_eq_true (UInt32.lt_iff_toNat_lt.mpr hlt)
      simp only [hcd, ↓reduceIte]
      have hclt := log.slots.toNat_lt
      have hi1 := toNat_succ k (by omega)
      have hsub : (k - drop).toNat = k.toNat - drop.toNat :=
        UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr hg)
      obtain ⟨out, k', heq, hsz, hread⟩ := ih (items.setIfInBounds (k - drop).toNat (items.getD k.toNat default))
        (k + 1) (by omega) (by omega) (by rw [Array.size_setIfInBounds]; exact hc) (by omega)
      refine ⟨out, k', heq, by rw [hsz, Array.size_setIfInBounds], fun p => ?_⟩
      rw [hread p, hi1, hsub, getD_set, getD_set]
      by_cases hp : k.toNat + 1 - drop.toNat ≤ p ∧ p < log.slots.toNat - drop.toNat
      · rw [if_pos hp, if_neg (by omega), if_pos (by omega)]
      · rw [if_neg hp]
        by_cases hpi : p = k.toNat - drop.toNat
        · rw [if_pos ⟨hpi.symm, by omega⟩, if_pos (by omega)]
          congr 1; omega
        · rw [if_neg (by omega), if_neg (by omega)]
    · have hcd : decide (k < log.slots) = false :=
        decide_eq_false (fun h => hlt (UInt32.lt_iff_toNat_lt.mp h))
      simp only [hcd, Bool.false_eq_true, ↓reduceIte]
      refine ⟨items, k, rfl, rfl, fun p => ?_⟩
      rw [if_neg (by omega)]

/-- Moving the slots of the records from the `K`-th on to the front gives
a log that refines `trim K`. -/
theorem refines_shift (h : Refines slots log m) (K : Nat) (hK : K ≤ m.recs.length) (d : UInt32)
    (hd : d.toNat = slen (m.recs.take K)) (first : UInt64) (hfirst : first.toNat = m.base + K)
    (out : Array SyncSlot) (hsz : out.size = slots.size)
    (hread : ∀ p, out.getD p default =
      if d.toNat - d.toNat ≤ p ∧ p < log.slots.toNat - d.toNat
      then slots.getD (p + d.toNat) default else slots.getD p default) :
    Refines out ⟨log.next, first, log.slots - d⟩ (m.trim K) := by
  have hS := h.slots_len
  have hfit := h.fits
  have hPle := slen_take_le m.recs K
  have hds : (log.slots - d).toNat = log.slots.toNat - d.toNat :=
    UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le]; omega)
  have hsplit := slen_split m.recs K
  have hcov := h.covers
  have hbase : first = log.base + UInt64.ofNat (m.recs.take K).length := by
    apply UInt64.toNat.inj
    have hb := h.base
    have hn := h.bound
    rw [hfirst, UInt64.toNat_add, UInt64.toNat_ofNat', List.length_take, Nat.min_eq_left hK, hb]
    rw [Nat.mod_eq_of_lt (a := K) (by omega), Nat.mod_eq_of_lt (by omega)]
  refine ⟨by rw [hsz]; exact h.size, by rw [hsz]; show (log.slots - d).toNat ≤ _; omega, h.next,
    hfirst, by show m.base + K + (m.recs.drop K).length = m.next; simp; omega, h.bound,
    fun r hr => h.nonempty r (List.mem_of_mem_drop hr), fun r hr => h.ok r (List.mem_of_mem_drop hr), ?_⟩
  show out.toList.take (log.slots - d).toNat = flat first (m.recs.drop K)
  apply take_eq_of_getD out default _ (by rw [hsz]; omega)
  · rw [flat_length]; omega
  · intro p hp
    rw [hread p, if_pos (by omega), hbase]
    have hsl := h.slot_at (p + d.toNat) (by omega)
    rw [← List.take_append_drop K m.recs, flat_append,
      List.getElem?_append_right (by rw [flat_length]; omega), flat_length] at hsl
    rw [← hsl]
    congr 1; omega

/-- **`sync_collect` drops exactly the acknowledged prefix.** On a log
with the invariant the call succeeds; with `low` the least of `log.next`
and the acknowledged counters, the result refines the model with its
records numbered below `low` trimmed — none when `low` is not above
`base`, and then the log and the slots are returned as given — and so has
the invariant. -/
theorem sync_collect_spec (h : Refines slots log m) (acked : Array UInt64) (ha : acked.size < 2 ^ 32)
    (fuel : Nat) (hf : slots.size + acked.size + 2 ≤ fuel) :
    ∃ log' out, sync_collect slots log acked fuel = some (.Ok log', out) ∧
      Refines out log' (m.trim (lowOf m.next acked.toList - m.base)) ∧ out.size = slots.size ∧
      log'.next = log.next ∧ (lowOf m.next acked.toList ≤ m.base → log' = log ∧ out = slots) := by
  have hN := size_toUInt32 slots h.size
  have hfit := h.fits
  have hS := h.slots_len
  have hc1 : decide (log.slots > slots.size.toUInt32) = false :=
    decide_eq_false (by
      show ¬ slots.size.toUInt32 < log.slots
      rw [UInt32.lt_iff_toNat_lt, hN]; omega)
  obtain ⟨low, i', hl1, hlow⟩ := collect_loop1 acked ha fuel log.next 0 (Nat.zero_le _)
    (by show acked.size - 0 < fuel; omega)
  rw [show (0 : UInt32).toNat = 0 from rfl, List.drop_zero, h.next] at hlow
  unfold sync_collect
  simp only [hc1, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind, Option.pure_def, hl1,
    Option.bind_some]
  by_cases hle : lowOf m.next acked.toList ≤ m.base
  · have hcd : decide (low ≤ log.base) = true :=
      decide_eq_true (by rw [UInt64.le_iff_toNat_le, hlow, h.base]; exact hle)
    simp only [hcd, ↓reduceIte, Option.bind_some]
    refine ⟨log, slots, rfl, ?_, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
    rw [Nat.sub_eq_zero_of_le hle]
    exact h
  · have hcd : decide (low ≤ log.base) = false :=
      decide_eq_false (by rw [UInt64.le_iff_toNat_le, hlow, h.base]; exact hle)
    simp only [hcd, Bool.false_eq_true, ↓reduceIte]
    have hln := lowOf_le acked.toList m.next
    have hcov := h.covers
    have hK : lowOf m.next acked.toList - m.base ≤ m.recs.length := by omega
    have hPle := slen_take_le m.recs (lowOf m.next acked.toList - m.base)
    obtain ⟨d, hl2, hd⟩ := collect_loop2 h low _ hK (by rw [hlow]; omega) fuel 0 (Nat.zero_le _)
      (by show _ - 0 < fuel; omega)
    obtain ⟨out, k', hl3, hsz, hread⟩ := collect_loop3 log d fuel slots d (Nat.le_refl _) (by omega)
      hfit (by omega)
    rw [hl2]
    simp only [Option.bind_some, hl3]
    exact ⟨_, out, rfl, refines_shift h _ hK d hd low (by rw [hlow]; omega) out hsz hread, hsz, rfl,
      fun hh => absurd hh hle⟩

end Oak.Stdlib.Crdt.SyncRefinement
