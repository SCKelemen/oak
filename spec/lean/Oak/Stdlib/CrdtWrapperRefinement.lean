import Oak.Stdlib.CrdtDotsAssignRefinement
import Oak.Stdlib.CrdtRemoveWinsLaws
import Oak.Stdlib.CrdtMapLaws

/-!
# Oak.Stdlib.CrdtWrapperRefinement — the remove-wins set and the map of registers

Continues `CrdtDotsAssignRefinement.lean` over the same extraction: the
public wrappers of `stdlib/crdt_dots.oak` whose keys are packed words.
Every theorem is about the extracted functions, for every input.

* **Packed keys and the models** (`DotStore.unpack`, `unpack_assign`,
  `unpack_clear`). The models of `CrdtRemoveWinsLaws.lean` and
  `CrdtMapLaws.lean` are dot stores over pairs; the code's store is over
  `u64` words. `unpack pack dom s` is the store over pairs whose entries
  are the entries of `s` at the packed word. `assign` and `clear` commute
  with it when the packing is injective on `dom` and the drop predicates
  agree.
* **The remove-wins set.** The key of `(elem, polarity)` is
  `2 * elem + polarity` (`rwKey`), injective for `elem ≤ I64_MAX_U64`
  (`rwKey_inj`), and every word is the key of one such pair
  (`rwStore_entries`: `rwStore` loses nothing). `rwset_event` on a sorted
  prefix is one `dots_assign` at the range `[lo, hi)` of the entries of
  either polarity of `elem` (`rwset_event_eq`, `RwRange`: `dots_lower` and
  two `dots_upper` calls, none of which writes), for every outcome of
  `dots_assign`; `elem > I64_MAX_U64` is `Err(.Invalid)` with nothing
  written (`rwset_event_invalid`). On a state `dots_valid` accepts, with
  room, the state after denotes the model's `assign` over both keys of the
  element (`rwset_event_refines`), so the four public wrappers are the
  model's `rwAdd` and `rwRemove` (`rwset_add_delta_refines`,
  `rwset_add_refines`, `rwset_remove_delta_refines`,
  `rwset_remove_refines`).
* **The map of registers.** The key of `(k, value)` is `k << 32 | value`
  (`ormapKey`, injective: `ormapKey_inj`; `mapStore_entries`: `mapStore`
  loses nothing). `ormap_span` on a sorted prefix returns the range of the
  entries whose high 32 bits are `k` (`ormap_span_spec`, `MapRange`: two
  `dots_lower` calls, or one and `count` for `k = 2^32 - 1`).
  `ormap_put_event` is one `dots_assign` at that range
  (`ormap_put_event_eq`), `ormap_remove_delta` one `dots_clear`
  (`ormap_remove_delta_eq`), for every outcome. On a state `dots_valid`
  accepts they denote the model's `OrMap.put` and `OrMap.remove`
  (`ormap_put_delta_refines`, `ormap_put_refines`,
  `ormap_remove_delta_refines`, `ormap_remove_refines`).
* **The delta-mutator law, wrapper by wrapper** (`DeltaLaw`;
  `awset_add_delta_law`, `awset_remove_delta_law`,
  `mvreg_write_delta_law`, `rwset_add_delta_law`,
  `rwset_remove_delta_law`, `ormap_put_delta_law`,
  `ormap_remove_delta_law`). For each public function that returns a
  delta: on a state in which a dot is attached to one key
  (`DotsFunctional`) and a count below `2 ^ 32 - 1`, `dots_apply_delta`
  given the state the function started from, the returned live entry and
  the entries it recorded in `dead` returns `Ok` and leaves the entries,
  the vector and the cloud the function left. The flags and the
  set-valued map are covered through their `_eq` theorems.

The hypotheses are those of `dots_assign_refines` and `dots_clear_refines`
with the range and the sort guarantee discharged: sizes below `2 ^ 32`,
`count` inside the storage, `DotsChecked` on the state before, an actor of
the vector with a sequence number left, and a cloud without a dot of the
actor.
-/

namespace Oak.Stdlib.Crdt

namespace DotStore

variable {κ κ' : Type}

/-- The store over decoded keys: an entry under `a` is an entry of `s`
under the packed key `pack a`, for the `a` of the packing's domain. -/
def unpack (pack : κ' → κ) (dom : κ' → Prop) (s : DotStore κ) : DotStore κ' where
  entries := fun e => dom e.1 ∧ s.entries (pack e.1, e.2)
  ctx := s.ctx

/-- `assign` commutes with unpacking, for a packing injective at the new
key and drop predicates that agree through it. -/
theorem unpack_assign (pack : κ' → κ) (dom : κ' → Prop) (s : DotStore κ) (drop : κ → Prop)
    (drop' : κ' → Prop) (key : κ') (dot : Dot) (hdom : dom key)
    (hinj : ∀ a, dom a → pack a = pack key → a = key)
    (hdrop : ∀ a, dom a → (drop (pack a) ↔ drop' a)) :
    unpack pack dom (assign s drop (pack key) dot) = assign (unpack pack dom s) drop' key dot := by
  apply ext
  · rintro ⟨a, d⟩
    simp only [unpack, assign]
    constructor
    · rintro ⟨ha, h | ⟨h1, h2⟩⟩
      · have h' := Prod.mk.inj h
        exact Or.inl (Prod.ext (hinj a ha h'.1) h'.2)
      · exact Or.inr ⟨⟨ha, h1⟩, fun hd => h2 ((hdrop a ha).mpr hd)⟩
    · rintro (h | ⟨⟨ha, h1⟩, h2⟩)
      · have h' := Prod.mk.inj h
        have h1 : a = key := h'.1
        have h2 : d = dot := h'.2
        rw [h1, h2]
        exact ⟨hdom, Or.inl rfl⟩
      · exact ⟨ha, Or.inr ⟨h1, fun hd => h2 ((hdrop a ha).mp hd)⟩⟩
  · intro d; exact Iff.rfl

/-- `clear` commutes with unpacking. -/
theorem unpack_clear (pack : κ' → κ) (dom : κ' → Prop) (s : DotStore κ) (drop : κ → Prop)
    (drop' : κ' → Prop) (hdrop : ∀ a, dom a → (drop (pack a) ↔ drop' a)) :
    unpack pack dom (clear s drop) = clear (unpack pack dom s) drop' := by
  apply ext
  · rintro ⟨a, d⟩
    simp only [unpack, clear]
    constructor
    · rintro ⟨ha, h1, h2⟩
      exact ⟨⟨ha, h1⟩, fun hd => h2 ((hdrop a ha).mpr hd)⟩
    · rintro ⟨⟨ha, h1⟩, h2⟩
      exact ⟨ha, h1, fun hd => h2 ((hdrop a ha).mp hd)⟩
  · intro d; exact Iff.rfl

end DotStore

namespace WrapperRefinement

open Oak.Stdlib.Crdt.MergeRefinement
open Oak.Stdlib.Crdt.MutatorRefinement
open Oak.Stdlib.Crdt.DotsMutatorRefinement
open Oak.Stdlib.Crdt.DotsAssignRefinement

/-! ## The searches, by index -/

/-- The keys of a sorted prefix do not decrease. -/
theorem sorted_keys (entries : Array Dotted) (n : Nat) (hn : n ≤ entries.size)
    (hs : EntriesSorted (entries.toList.take n)) :
    ∀ p q, p < q → q < n → (entries.getD p default).key ≤ (entries.getD q default).key := by
  intro p q hpq hq
  have := (dottedLess_iff _ _).mp (take_pairwise_getD _ entries default n hn hs p q hpq hq)
  rw [UInt64.le_iff_toNat_le]; omega

/-- `dots_lower` returns the first index whose key is not below `key`, and
does not write. -/
theorem lower_spec (entries : Array Dotted) (count : UInt32) (key : UInt64)
    (hmono : ∀ p q, p < q → q < count.toNat →
      (entries.getD p default).key ≤ (entries.getD q default).key)
    (fuel : Nat) (hf : count.toNat < fuel) :
    ∃ lo, dots_lower entries count key fuel = some (lo, entries) ∧ lo.toNat ≤ count.toNat ∧
      (∀ p, p < lo.toNat → (entries.getD p default).key < key) ∧
      (∀ p, lo.toNat ≤ p → p < count.toNat → key ≤ (entries.getD p default).key) := by
  obtain ⟨lo, hi0, hlow, hlo, hbelow, habove⟩ := dots_lower_loop entries count.toNat hmono key fuel 0
    count (by simp) (Nat.le_refl _) (by simp) (by intro p hp hps; omega) (by simp; omega)
  refine ⟨lo, ?_, hlo, hbelow, fun p h1 h2 => UInt64.not_lt.mp (habove p h1 h2)⟩
  unfold dots_lower
  simp only [Option.bind_eq_bind, hlow, Option.bind_some]
  rfl

/-- `dots_upper` from an index at which the keys are at least `key`: it
returns the end of the run of `key`, the keys from there on are greater,
and it does not write. -/
theorem upper_spec (entries : Array Dotted) (count from_ : UInt32) (key : UInt64)
    (hmono : ∀ p q, p < q → q < count.toNat →
      (entries.getD p default).key ≤ (entries.getD q default).key)
    (hfrom : from_.toNat ≤ count.toNat)
    (hge : ∀ p, from_.toNat ≤ p → p < count.toNat → key ≤ (entries.getD p default).key)
    (fuel : Nat) (hf : count.toNat < fuel) :
    ∃ hi, dots_upper entries count from_ key fuel = some (hi, entries) ∧
      from_.toNat ≤ hi.toNat ∧ hi.toNat ≤ count.toNat ∧
      (∀ p, from_.toNat ≤ p → p < hi.toNat → (entries.getD p default).key = key) ∧
      (∀ p, hi.toNat ≤ p → p < count.toNat → key < (entries.getD p default).key) := by
  obtain ⟨hi, hup, h1, h2, h3, h4⟩ := dots_upper_loop entries count key fuel from_ hfrom (by omega)
  refine ⟨hi, ?_, h1, h2, h3, ?_⟩
  · unfold dots_upper
    simp only [Option.bind_eq_bind, hup, Option.bind_some]
    rfl
  · intro p hp1 hp2
    have hhi : hi.toNat < count.toNat := by omega
    have hne := h4 hhi
    have hge' := hge hi.toNat h1 hhi
    have hle : (entries.getD hi.toNat default).key ≤ (entries.getD p default).key := by
      by_cases hph : p = hi.toNat
      · rw [hph]; exact UInt64.le_refl _
      · exact hmono _ _ (by omega) hp2
    rw [UInt64.lt_iff_toNat_lt]
    rw [UInt64.le_iff_toNat_le] at hle hge'
    have : (entries.getD hi.toNat default).key.toNat ≠ key.toNat := fun h => hne (UInt64.toNat.inj h)
    omega

/-- The result of `delta_count`. -/
def deltaCount : Result_Delta_Error → Result_u32_Error
  | .Ok d => .Ok d.count
  | .Err e => .Err e

/-! ## The remove-wins set: key packing -/

/-- The polarity bit of a key: 1 for an add event, 0 for a remove event. -/
def polBit : Bool → UInt64
  | true => 1
  | false => 0

/-- The packed key of the remove-wins set: `2 * elem + polarity`. -/
def rwKey (elem : UInt64) (b : Bool) : UInt64 := (elem <<< (1 : UInt64)) ||| polBit b

theorem rw_next (elem x : UInt64) (h : elem <<< 1 < x) : (elem <<< 1 ||| 1) ≤ x := by
  bv_decide (config := { timeout := 120 })

theorem rw_shift_even (elem x : UInt64) (he : elem ≤ I64_MAX_U64) (h : x = elem <<< 1) :
    x >>> 1 = elem := by
  unfold I64_MAX_U64 at he
  bv_decide (config := { timeout := 120 })

theorem rw_shift_odd (elem x : UInt64) (he : elem ≤ I64_MAX_U64) (h : x = elem <<< 1 ||| 1) :
    x >>> 1 = elem := by
  unfold I64_MAX_U64 at he
  bv_decide (config := { timeout := 120 })

theorem rw_below (elem x : UInt64) (b : Bool) (h : x < elem <<< 1) :
    ¬ x >>> 1 = elem ∧ x < rwKey elem b := by
  cases b <;> simp only [rwKey, polBit] <;> constructor <;> bv_decide (config := { timeout := 120 })

theorem rw_above (elem x : UInt64) (b : Bool) (h : elem <<< 1 ||| 1 < x) :
    ¬ x >>> 1 = elem ∧ rwKey elem b < x := by
  cases b <;> simp only [rwKey, polBit] <;> constructor <;> bv_decide (config := { timeout := 120 })

/-- The packing is injective on elements below `2 ^ 63`. -/
theorem rwKey_inj (a e : UInt64) (ba be : Bool) (ha : a ≤ I64_MAX_U64) (he : e ≤ I64_MAX_U64)
    (h : rwKey a ba = rwKey e be) : a = e ∧ ba = be := by
  unfold I64_MAX_U64 at ha he
  cases ba <;> cases be <;> simp only [rwKey, polBit] at h <;>
    refine ⟨?_, ?_⟩ <;> first | rfl | bv_decide (config := { timeout := 120 })

/-- The element of a packed key. -/
theorem rwKey_shift (a : UInt64) (b : Bool) (ha : a ≤ I64_MAX_U64) : rwKey a b >>> 1 = a := by
  unfold I64_MAX_U64 at ha
  cases b <;> simp only [rwKey, polBit] <;> bv_decide (config := { timeout := 120 })

/-- Every word is a packed key. -/
theorem rwKey_surj (x : UInt64) :
    x >>> 1 ≤ I64_MAX_U64 ∧ rwKey (x >>> 1) (x &&& 1 == 1) = x := by
  unfold I64_MAX_U64
  refine ⟨by bv_decide (config := { timeout := 120 }), ?_⟩
  by_cases hx : x &&& 1 = 1
  · have hb : (x &&& 1 == 1) = true := beq_iff_eq.mpr hx
    rw [hb]
    simp only [rwKey, polBit]
    bv_decide (config := { timeout := 120 })
  · have hb : (x &&& 1 == 1) = false := by
      rw [Bool.eq_false_iff]; exact fun h => hx (beq_iff_eq.mp h)
    rw [hb]
    simp only [rwKey, polBit]
    bv_decide (config := { timeout := 120 })

/-- The remove-wins set a store of packed keys denotes: the model's store
over `(element, polarity)`. -/
def rwStore (s : DotStore UInt64) : DotStore (UInt64 × Bool) :=
  DotStore.unpack (fun p => rwKey p.1 p.2) (fun p => p.1 ≤ I64_MAX_U64) s

/-- `rwStore` loses no entry: the entry under a word is the entry under the
pair it packs. -/
theorem rwStore_entries (s : DotStore UInt64) (x : UInt64) (d : Dot) :
    (rwStore s).entries ((x >>> 1, x &&& 1 == 1), d) ↔ s.entries (x, d) := by
  obtain ⟨h1, h2⟩ := rwKey_surj x
  show (x >>> 1 ≤ I64_MAX_U64 ∧ s.entries (rwKey (x >>> 1) (x &&& 1 == 1), d)) ↔ _
  rw [h2]
  exact ⟨fun h => h.2, fun h => ⟨h1, h⟩⟩

theorem rwStore_ctx (s : DotStore UInt64) (d : Dot) : (rwStore s).ctx d ↔ s.ctx d := Iff.rfl

/-- An `assign` that drops both keys of `elem` is the model's `assign`
over `rwDrop elem`. -/
theorem rwStore_assign (s : DotStore UInt64) (elem : UInt64) (b : Bool) (dot : Dot)
    (helem : elem ≤ I64_MAX_U64) :
    rwStore (DotStore.assign s (fun k => k >>> 1 = elem) (rwKey elem b) dot) =
      DotStore.assign (rwStore s) (DotStore.rwDrop elem) (elem, b) dot := by
  have h := DotStore.unpack_assign (fun p : UInt64 × Bool => rwKey p.1 p.2)
    (fun p : UInt64 × Bool => p.1 ≤ I64_MAX_U64) s (fun k => k >>> 1 = elem) (DotStore.rwDrop elem)
    (elem, b) dot helem
    (fun a ha h => by
      obtain ⟨h1, h2⟩ := rwKey_inj a.1 elem a.2 b ha helem h
      exact Prod.ext h1 h2)
    (fun a ha => by
      show rwKey a.1 a.2 >>> 1 = elem ↔ a.1 = elem
      rw [rwKey_shift a.1 a.2 ha])
  exact h

/-! ## `rwset_event` -/

/-- `[lo, hi)` is the range of the live entries of `elem`, of either
polarity: smaller keys below it, greater keys from `hi` on. -/
def RwRange (entries : Array Dotted) (count : UInt32) (elem : UInt64) (lo hi : UInt32) : Prop :=
  lo.toNat ≤ hi.toNat ∧ hi.toNat ≤ count.toNat ∧
    (∀ e, e ∈ (entries.toList.take count.toNat).take lo.toNat → e.key < elem <<< 1) ∧
    (∀ e, e ∈ ((entries.toList.take count.toNat).drop lo.toNat).take (hi.toNat - lo.toNat) →
      e.key >>> 1 = elem) ∧
    (∀ e, e ∈ (entries.toList.take count.toNat).drop hi.toNat → (elem <<< 1 ||| 1) < e.key)

/-- **`rwset_event` is one `dots_assign`.** On a sorted live prefix and an
element below `2 ^ 63`, the three searches return the range of the
element's entries without writing, and the result is that of `dots_assign`
at that range under the packed key — whatever `dots_assign` returns. -/
theorem rwset_event_eq (entries : Array Dotted) (count : UInt32) (vv : Array UInt64)
    (actor : UInt32) (elem : UInt64) (b : Bool) (dead : Array Dotted) (record : Bool)
    (he : entries.size < 2 ^ 32) (hcount : count.toNat ≤ entries.size)
    (hs : EntriesSorted (entries.toList.take count.toNat)) (helem : elem ≤ I64_MAX_U64)
    (fuel : Nat) (hf : count.toNat < fuel) :
    ∃ lo hi, RwRange entries count elem lo hi ∧
      rwset_event entries count vv actor elem (polBit b) dead record fuel =
        dots_assign entries count vv actor (rwKey elem b) lo hi dead record fuel := by
  have hmono := sorted_keys entries count.toNat hcount hs
  obtain ⟨lo, hlow, hlo, l1, l2⟩ := lower_spec entries count (elem <<< 1) hmono fuel hf
  obtain ⟨mid, hup1, m1, m2, m3, m4⟩ :=
    upper_spec entries count lo (elem <<< 1) hmono hlo l2 fuel hf
  obtain ⟨hi, hup2, h1, h2, h3, h4⟩ := upper_spec entries count mid (elem <<< 1 ||| 1) hmono m2
    (fun p hp1 hp2 => rw_next elem _ (m4 p hp1 hp2)) fuel hf
  refine ⟨lo, hi, ⟨by omega, h2, ?_, ?_, ?_⟩, ?_⟩
  · intro e he'
    rw [List.take_take, Nat.min_eq_left hlo] at he'
    obtain ⟨p, hp, rfl⟩ := (mem_take_iff entries default lo.toNat (by omega) e).mp he'
    exact l1 p hp
  · intro e he'
    rw [← removed_eq _ _ _ count.toNat h2] at he'
    obtain ⟨p, hp1, hp2, rfl⟩ :=
      (mem_slice_iff entries default lo.toNat hi.toNat (by omega) e).mp he'
    by_cases hpm : p < mid.toNat
    · exact rw_shift_even elem _ helem (m3 p hp1 hpm)
    · exact rw_shift_odd elem _ helem (h3 p (by omega) hp2)
  · intro e he'
    rw [List.drop_take] at he'
    obtain ⟨p, hp1, hp2, rfl⟩ :=
      (mem_slice_iff entries default hi.toNat count.toNat hcount e).mp he'
    exact h4 p hp1 hp2
  · unfold rwset_event
    have hinv : decide (elem > I64_MAX_U64) = false := decide_eq_false (UInt64.not_lt.mpr helem)
    simp only [shape_ok entries count he hcount, hinv, Bool.false_eq_true, ↓reduceIte,
      Option.bind_eq_bind, hlow, hup1, hup2, Option.bind_some, Option.pure_def, rwKey]
    cases dots_assign entries count vv actor (elem <<< 1 ||| polBit b) lo hi dead record fuel <;> rfl

/-- An element of `2 ^ 63` or more is refused, and nothing is written. -/
theorem rwset_event_invalid (entries : Array Dotted) (count : UInt32) (vv : Array UInt64)
    (actor : UInt32) (elem polarity : UInt64) (dead : Array Dotted) (record : Bool)
    (he : entries.size < 2 ^ 32) (hcount : count.toNat ≤ entries.size)
    (helem : I64_MAX_U64 < elem) (fuel : Nat) :
    rwset_event entries count vv actor elem polarity dead record fuel =
      some (.Err .Invalid, entries, vv, dead) := by
  unfold rwset_event
  have hinv : decide (elem > I64_MAX_U64) = true := decide_eq_true helem
  simp only [shape_ok entries count he hcount, hinv, Bool.false_eq_true, ↓reduceIte,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def]

/-- **`rwset_event` refines the model.** On a state `dots_valid` accepts,
an element below `2 ^ 63`, an actor of the vector with a sequence number
left and a cloud without a dot of `actor`: the searches return the range
of the element's entries, and with room the call is `Ok`, the state after
is `assignState` at that range, satisfies `DotsChecked`, and denotes the
model's `assign` that drops both keys of the element and adds
`(elem, polarity)` under the actor's next dot, which was not in the
context. -/
theorem rwset_event_refines (entries : Array Dotted) (count : UInt32) (vv : Array UInt64)
    (cl : List UInt64) (actor : UInt32) (elem : UInt64) (b : Bool) (dead : Array Dotted)
    (record : Bool)
    (he : entries.size < 2 ^ 32) (hd : dead.size < 2 ^ 32) (hcount : count.toNat ≤ entries.size)
    (c : DotsChecked (liveOf entries count vv cl)) (helem : elem ≤ I64_MAX_U64)
    (ha : actor.toNat < vv.size) (hv : vv.getD actor.toNat 0 < DOT_SEQ_MAX)
    (hcloud : ∀ d, d ∈ cl → dotActor d ≠ actor) (fuel : Nat) (hf : count.toNat + 1 < fuel) :
    ∃ lo hi, RwRange entries count elem lo hi ∧
      (¬ AssignFull entries dead count lo hi record →
        ∃ out out_dead,
          rwset_event entries count vv actor elem (polBit b) dead record fuel =
            some (.Ok ⟨count + 1 - (hi - lo), ⟨rwKey elem b, nextDot vv actor⟩, true,
                if record then hi - lo else 0⟩,
              out, vv.setIfInBounds actor.toNat (vv.getD actor.toNat 0 + 1), out_dead) ∧
          out.size = entries.size ∧ out_dead.size = dead.size ∧
          liveOf out (count + 1 - (hi - lo))
              (vv.setIfInBounds actor.toNat (vv.getD actor.toNat 0 + 1)) cl =
            assignState (liveOf entries count vv cl) lo.toNat hi.toNat actor (rwKey elem b) ∧
          DotsChecked
            (assignState (liveOf entries count vv cl) lo.toNat hi.toNat actor (rwKey elem b)) ∧
          rwStore (dotsOf
              (assignState (liveOf entries count vv cl) lo.toNat hi.toNat actor (rwKey elem b))) =
            DotStore.assign (rwStore (dotsOf (liveOf entries count vv cl))) (DotStore.rwDrop elem)
              (elem, b) (dotOf (nextDot vv actor)) ∧
          ¬ (dotsOf (liveOf entries count vv cl)).ctx (dotOf (nextDot vv actor))) := by
  obtain ⟨lo, hi, hr, heq⟩ := rwset_event_eq entries count vv actor elem b dead record he hcount
    c.1.entries_sorted helem fuel (by omega)
  refine ⟨lo, hi, hr, fun hroom => ?_⟩
  obtain ⟨h1, h2, r1, r2, r3⟩ := hr
  obtain ⟨out, out_dead, heq', hosz, hdsz, hlive, hchk, hmodel, hfresh⟩ :=
    dots_assign_refines entries count vv cl actor (rwKey elem b) lo hi dead record
      (fun k => k >>> 1 = elem) he hd h1 h2 hcount c ha hv hroom
      (fun e h => (dottedLess_iff _ _).mpr
        (Or.inl (UInt64.lt_iff_toNat_lt.mp (rw_below elem e.key b (r1 e h)).2)))
      (fun e h => (dottedLess_iff _ _).mpr
        (Or.inl (UInt64.lt_iff_toNat_lt.mp (rw_above elem e.key b (r3 e h)).2)))
      (fun e h => (rw_below elem e.key b (r1 e h)).1) r2
      (fun e h => (rw_above elem e.key b (r3 e h)).1) hcloud fuel hf
  refine ⟨out, out_dead, heq.trans heq', hosz, hdsz, hlive, hchk, ?_, hfresh⟩
  rw [hmodel]
  exact rwStore_assign _ elem b _ helem

/-! ## The four public wrappers of the remove-wins set -/

theorem rwset_add_delta_eq (entries : Array Dotted) (count : UInt32) (vv : Array UInt64)
    (actor : UInt32) (elem : UInt64) (dead : Array Dotted) (fuel : Nat) :
    rwset_add_delta entries count vv actor elem dead fuel =
      rwset_event entries count vv actor elem (polBit true) dead true fuel := by
  unfold rwset_add_delta
  simp only [Option.bind_eq_bind, Option.pure_def, polBit]
  cases rwset_event entries count vv actor elem 1 dead true fuel <;> rfl

theorem rwset_remove_delta_eq (entries : Array Dotted) (count : UInt32) (vv : Array UInt64)
    (actor : UInt32) (elem : UInt64) (dead : Array Dotted) (fuel : Nat) :
    rwset_remove_delta entries count vv actor elem dead fuel =
      rwset_event entries count vv actor elem (polBit false) dead true fuel := by
  unfold rwset_remove_delta
  simp only [Option.bind_eq_bind, Option.pure_def, polBit]
  cases rwset_event entries count vv actor elem 0 dead true fuel <;> rfl

theorem rwset_add_eq (entries : Array Dotted) (count : UInt32) (vv : Array UInt64)
    (actor : UInt32) (elem : UInt64) (fuel : Nat) :
    rwset_add entries count vv actor elem fuel =
      (rwset_event entries count vv actor elem (polBit true) (Array.replicate 1 default) false
        fuel).map (fun r => (deltaCount r.1, r.2.1, r.2.2.1)) := by
  unfold rwset_add
  simp only [Option.bind_eq_bind, Option.pure_def, polBit, delta_count]
  cases rwset_event entries count vv actor elem 1 (Array.replicate 1 default) false fuel with
  | none => rfl
  | some r => obtain ⟨r1, e, v, s⟩ := r; cases r1 <;> rfl

theorem rwset_remove_eq (entries : Array Dotted) (count : UInt32) (vv : Array UInt64)
    (actor : UInt32) (elem : UInt64) (fuel : Nat) :
    rwset_remove entries count vv actor elem fuel =
      (rwset_event entries count vv actor elem (polBit false) (Array.replicate 1 default) false
        fuel).map (fun r => (deltaCount r.1, r.2.1, r.2.2.1)) := by
  unfold rwset_remove
  simp only [Option.bind_eq_bind, Option.pure_def, polBit, delta_count]
  cases rwset_event entries count vv actor elem 0 (Array.replicate 1 default) false fuel with
  | none => rfl
  | some r => obtain ⟨r1, e, v, s⟩ := r; cases r1 <;> rfl

/-- **`rwset_add_delta` is the model's `rwAdd`.** -/
theorem rwset_add_delta_refines (entries : Array Dotted) (count : UInt32) (vv : Array UInt64)
    (cl : List UInt64) (actor : UInt32) (elem : UInt64) (dead : Array Dotted)
    (he : entries.size < 2 ^ 32) (hd : dead.size < 2 ^ 32) (hcount : count.toNat ≤ entries.size)
    (c : DotsChecked (liveOf entries count vv cl)) (helem : elem ≤ I64_MAX_U64)
    (ha : actor.toNat < vv.size) (hv : vv.getD actor.toNat 0 < DOT_SEQ_MAX)
    (hcloud : ∀ d, d ∈ cl → dotActor d ≠ actor) (fuel : Nat) (hf : count.toNat + 1 < fuel) :
    ∃ lo hi, RwRange entries count elem lo hi ∧
      (¬ AssignFull entries dead count lo hi true →
        ∃ out out_dead,
          rwset_add_delta entries count vv actor elem dead fuel =
            some (.Ok ⟨count + 1 - (hi - lo), ⟨rwKey elem true, nextDot vv actor⟩, true, hi - lo⟩,
              out, vv.setIfInBounds actor.toNat (vv.getD actor.toNat 0 + 1), out_dead) ∧
          liveOf out (count + 1 - (hi - lo))
              (vv.setIfInBounds actor.toNat (vv.getD actor.toNat 0 + 1)) cl =
            assignState (liveOf entries count vv cl) lo.toNat hi.toNat actor (rwKey elem true) ∧
          DotsChecked
            (assignState (liveOf entries count vv cl) lo.toNat hi.toNat actor (rwKey elem true)) ∧
          rwStore (dotsOf
              (assignState (liveOf entries count vv cl) lo.toNat hi.toNat actor (rwKey elem true))) =
            DotStore.rwAdd (rwStore (dotsOf (liveOf entries count vv cl))) elem
              (dotOf (nextDot vv actor))) := by
  obtain ⟨lo, hi, hr, hok⟩ := rwset_event_refines entries count vv cl actor elem true dead true
    he hd hcount c helem ha hv hcloud fuel hf
  refine ⟨lo, hi, hr, fun hroom => ?_⟩
  obtain ⟨out, out_dead, heq, _, _, hlive, hchk, hmodel, _⟩ := hok hroom
  refine ⟨out, out_dead, ?_, hlive, hchk, hmodel⟩
  rw [rwset_add_delta_eq]
  exact heq

/-- **`rwset_add`**, the form without a delta: the same state, and the new
count as the result. -/
theorem rwset_add_refines (entries : Array Dotted) (count : UInt32) (vv : Array UInt64)
    (cl : List UInt64) (actor : UInt32) (elem : UInt64)
    (he : entries.size < 2 ^ 32) (hcount : count.toNat ≤ entries.size)
    (c : DotsChecked (liveOf entries count vv cl)) (helem : elem ≤ I64_MAX_U64)
    (ha : actor.toNat < vv.size) (hv : vv.getD actor.toNat 0 < DOT_SEQ_MAX)
    (hcloud : ∀ d, d ∈ cl → dotActor d ≠ actor) (fuel : Nat) (hf : count.toNat + 1 < fuel) :
    ∃ lo hi, RwRange entries count elem lo hi ∧
      (¬ AssignFull entries (Array.replicate 1 default) count lo hi false →
        ∃ out,
          rwset_add entries count vv actor elem fuel =
            some (.Ok (count + 1 - (hi - lo)), out,
              vv.setIfInBounds actor.toNat (vv.getD actor.toNat 0 + 1)) ∧
          liveOf out (count + 1 - (hi - lo))
              (vv.setIfInBounds actor.toNat (vv.getD actor.toNat 0 + 1)) cl =
            assignState (liveOf entries count vv cl) lo.toNat hi.toNat actor (rwKey elem true) ∧
          DotsChecked
            (assignState (liveOf entries count vv cl) lo.toNat hi.toNat actor (rwKey elem true)) ∧
          rwStore (dotsOf
              (assignState (liveOf entries count vv cl) lo.toNat hi.toNat actor (rwKey elem true))) =
            DotStore.rwAdd (rwStore (dotsOf (liveOf entries count vv cl))) elem
              (dotOf (nextDot vv actor))) := by
  obtain ⟨lo, hi, hr, hok⟩ := rwset_event_refines entries count vv cl actor elem true
    (Array.replicate 1 default) false he (by simp) hcount c helem ha hv hcloud fuel hf
  refine ⟨lo, hi, hr, fun hroom => ?_⟩
  obtain ⟨out, out_dead, heq, _, _, hlive, hchk, hmodel, _⟩ := hok hroom
  refine ⟨out, ?_, hlive, hchk, hmodel⟩
  rw [rwset_add_eq, heq]
  rfl

/-- **`rwset_remove_delta` is the model's `rwRemove`.** -/
theorem rwset_remove_delta_refines (entries : Array Dotted) (count : UInt32) (vv : Array UInt64)
    (cl : List UInt64) (actor : UInt32) (elem : UInt64) (dead : Array Dotted)
    (he : entries.size < 2 ^ 32) (hd : dead.size < 2 ^ 32) (hcount : count.toNat ≤ entries.size)
    (c : DotsChecked (liveOf entries count vv cl)) (helem : elem ≤ I64_MAX_U64)
    (ha : actor.toNat < vv.size) (hv : vv.getD actor.toNat 0 < DOT_SEQ_MAX)
    (hcloud : ∀ d, d ∈ cl → dotActor d ≠ actor) (fuel : Nat) (hf : count.toNat + 1 < fuel) :
    ∃ lo hi, RwRange entries count elem lo hi ∧
      (¬ AssignFull entries dead count lo hi true →
        ∃ out out_dead,
          rwset_remove_delta entries count vv actor elem dead fuel =
            some (.Ok ⟨count + 1 - (hi - lo), ⟨rwKey elem false, nextDot vv actor⟩, true, hi - lo⟩,
              out, vv.setIfInBounds actor.toNat (vv.getD actor.toNat 0 + 1), out_dead) ∧
          liveOf out (count + 1 - (hi - lo))
              (vv.setIfInBounds actor.toNat (vv.getD actor.toNat 0 + 1)) cl =
            assignState (liveOf entries count vv cl) lo.toNat hi.toNat actor (rwKey elem false) ∧
          DotsChecked
            (assignState (liveOf entries count vv cl) lo.toNat hi.toNat actor (rwKey elem false)) ∧
          rwStore (dotsOf
              (assignState (liveOf entries count vv cl) lo.toNat hi.toNat actor (rwKey elem false))) =
            DotStore.rwRemove (rwStore (dotsOf (liveOf entries count vv cl))) elem
              (dotOf (nextDot vv actor))) := by
  obtain ⟨lo, hi, hr, hok⟩ := rwset_event_refines entries count vv cl actor elem false dead true
    he hd hcount c helem ha hv hcloud fuel hf
  refine ⟨lo, hi, hr, fun hroom => ?_⟩
  obtain ⟨out, out_dead, heq, _, _, hlive, hchk, hmodel, _⟩ := hok hroom
  refine ⟨out, out_dead, ?_, hlive, hchk, hmodel⟩
  rw [rwset_remove_delta_eq]
  exact heq

/-- **`rwset_remove`**, the form without a delta. -/
theorem rwset_remove_refines (entries : Array Dotted) (count : UInt32) (vv : Array UInt64)
    (cl : List UInt64) (actor : UInt32) (elem : UInt64)
    (he : entries.size < 2 ^ 32) (hcount : count.toNat ≤ entries.size)
    (c : DotsChecked (liveOf entries count vv cl)) (helem : elem ≤ I64_MAX_U64)
    (ha : actor.toNat < vv.size) (hv : vv.getD actor.toNat 0 < DOT_SEQ_MAX)
    (hcloud : ∀ d, d ∈ cl → dotActor d ≠ actor) (fuel : Nat) (hf : count.toNat + 1 < fuel) :
    ∃ lo hi, RwRange entries count elem lo hi ∧
      (¬ AssignFull entries (Array.replicate 1 default) count lo hi false →
        ∃ out,
          rwset_remove entries count vv actor elem fuel =
            some (.Ok (count + 1 - (hi - lo)), out,
              vv.setIfInBounds actor.toNat (vv.getD actor.toNat 0 + 1)) ∧
          liveOf out (count + 1 - (hi - lo))
              (vv.setIfInBounds actor.toNat (vv.getD actor.toNat 0 + 1)) cl =
            assignState (liveOf entries count vv cl) lo.toNat hi.toNat actor (rwKey elem false) ∧
          DotsChecked
            (assignState (liveOf entries count vv cl) lo.toNat hi.toNat actor (rwKey elem false)) ∧
          rwStore (dotsOf
              (assignState (liveOf entries count vv cl) lo.toNat hi.toNat actor (rwKey elem false))) =
            DotStore.rwRemove (rwStore (dotsOf (liveOf entries count vv cl))) elem
              (dotOf (nextDot vv actor))) := by
  obtain ⟨lo, hi, hr, hok⟩ := rwset_event_refines entries count vv cl actor elem false
    (Array.replicate 1 default) false he (by simp) hcount c helem ha hv hcloud fuel hf
  refine ⟨lo, hi, hr, fun hroom => ?_⟩
  obtain ⟨out, out_dead, heq, _, _, hlive, hchk, hmodel, _⟩ := hok hroom
  refine ⟨out, ?_, hlive, hchk, hmodel⟩
  rw [rwset_remove_eq, heq]
  rfl

/-! ## The map of registers: key packing -/

theorem ormap_key_eq (k low : UInt32) (fuel : Nat) :
    ormap_key k low fuel = some (ormapKey k low) := rfl

theorem ormapKey_zero (k : UInt32) : ormapKey k 0 = k.toUInt64 <<< 32 := by
  unfold ormapKey
  bv_decide (config := { timeout := 120 })

theorem map_below (k : UInt32) (x : UInt64) (h : x < k.toUInt64 <<< 32) :
    x >>> 32 < k.toUInt64 := by
  bv_decide (config := { timeout := 120 })

theorem map_mid (k : UInt32) (x : UInt64) (hk : k.toUInt64 ≠ ORMAP_LOW)
    (h1 : k.toUInt64 <<< 32 ≤ x) (h2 : x < (k.toUInt64 + 1) <<< 32) : x >>> 32 = k.toUInt64 := by
  unfold ORMAP_LOW at hk
  bv_decide (config := { timeout := 120 })

theorem map_mid_last (k : UInt32) (x : UInt64) (hk : k.toUInt64 = ORMAP_LOW)
    (h1 : k.toUInt64 <<< 32 ≤ x) : x >>> 32 = k.toUInt64 := by
  unfold ORMAP_LOW at hk
  bv_decide (config := { timeout := 120 })

theorem map_above (k : UInt32) (x : UInt64) (hk : k.toUInt64 ≠ ORMAP_LOW)
    (h : (k.toUInt64 + 1) <<< 32 ≤ x) : k.toUInt64 < x >>> 32 := by
  unfold ORMAP_LOW at hk
  bv_decide (config := { timeout := 120 })

theorem map_order (k : UInt32) (x : UInt64) (hk : k.toUInt64 ≠ ORMAP_LOW)
    (h1 : x < k.toUInt64 <<< 32) (h2 : (k.toUInt64 + 1) <<< 32 ≤ x) : False := by
  unfold ORMAP_LOW at hk
  bv_decide (config := { timeout := 120 })

theorem map_lt_key (k v : UInt32) (x : UInt64) (h : x >>> 32 < k.toUInt64) : x < ormapKey k v := by
  unfold ormapKey
  bv_decide (config := { timeout := 120 })

theorem map_key_lt (k v : UInt32) (x : UInt64) (h : k.toUInt64 < x >>> 32) : ormapKey k v < x := by
  unfold ormapKey
  bv_decide (config := { timeout := 120 })

/-- The packing of the map is injective. -/
theorem ormapKey_inj (a k av v : UInt32) (h : ormapKey a av = ormapKey k v) : a = k ∧ av = v := by
  unfold ormapKey at h
  constructor <;> bv_decide (config := { timeout := 120 })

/-- The map key of a packed key. -/
theorem ormapKey_shift (a k av : UInt32) : ormapKey a av >>> 32 = k.toUInt64 ↔ a = k := by
  unfold ormapKey
  constructor <;> intro h <;> bv_decide (config := { timeout := 120 })

/-- Every word is a packed key. -/
theorem ormapKey_surj (x : UInt64) : ormapKey (x >>> 32).toUInt32 x.toUInt32 = x := by
  unfold ormapKey
  bv_decide (config := { timeout := 120 })

/-- The map a store of packed keys denotes: the model's store over
`(map key, embedded value)`. -/
def mapStore (s : DotStore UInt64) : DotStore (UInt32 × UInt32) :=
  DotStore.unpack (fun p => ormapKey p.1 p.2) (fun _ => True) s

/-- `mapStore` loses no entry. -/
theorem mapStore_entries (s : DotStore UInt64) (x : UInt64) (d : Dot) :
    (mapStore s).entries (((x >>> 32).toUInt32, x.toUInt32), d) ↔ s.entries (x, d) := by
  show (True ∧ s.entries (ormapKey (x >>> 32).toUInt32 x.toUInt32, d)) ↔ _
  rw [ormapKey_surj x]
  exact ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩

theorem mapStore_ctx (s : DotStore UInt64) (d : Dot) : (mapStore s).ctx d ↔ s.ctx d := Iff.rfl

/-- An `assign` that drops the range of `k` is the model's `put`. -/
theorem mapStore_assign (s : DotStore UInt64) (k v : UInt32) (dot : Dot) :
    mapStore (DotStore.assign s (fun key => key >>> 32 = k.toUInt64) (ormapKey k v) dot) =
      OrMap.put (mapStore s) k v dot := by
  have h := DotStore.unpack_assign (fun p : UInt32 × UInt32 => ormapKey p.1 p.2) (fun _ => True) s
    (fun key => key >>> 32 = k.toUInt64) (OrMap.keyOf k) (k, v) dot trivial
    (fun a _ h => by
      obtain ⟨h1, h2⟩ := ormapKey_inj a.1 k a.2 v h
      exact Prod.ext h1 h2)
    (fun a _ => by
      show ormapKey a.1 a.2 >>> 32 = k.toUInt64 ↔ a.1 = k
      exact ormapKey_shift a.1 k a.2)
  exact h

/-- A `clear` of the range of `k` is the model's `remove`. -/
theorem mapStore_clear (s : DotStore UInt64) (k : UInt32) :
    mapStore (DotStore.clear s (fun key => key >>> 32 = k.toUInt64)) =
      OrMap.remove (mapStore s) k := by
  have h := DotStore.unpack_clear (fun p : UInt32 × UInt32 => ormapKey p.1 p.2) (fun _ => True) s
    (fun key => key >>> 32 = k.toUInt64) (OrMap.keyOf k)
    (fun a _ => by
      show ormapKey a.1 a.2 >>> 32 = k.toUInt64 ↔ a.1 = k
      exact ormapKey_shift a.1 k a.2)
  exact h

/-! ## `ormap_span` -/

/-- `[lo, hi)` is the range of the live entries of map key `k`: the keys
below it have a smaller high half, the keys from `hi` on a greater one. -/
def MapRange (entries : Array Dotted) (count : UInt32) (k : UInt32) (lo hi : UInt32) : Prop :=
  lo.toNat ≤ hi.toNat ∧ hi.toNat ≤ count.toNat ∧
    (∀ e, e ∈ (entries.toList.take count.toNat).take lo.toNat → e.key >>> 32 < k.toUInt64) ∧
    (∀ e, e ∈ ((entries.toList.take count.toNat).drop lo.toNat).take (hi.toNat - lo.toNat) →
      e.key >>> 32 = k.toUInt64) ∧
    (∀ e, e ∈ (entries.toList.take count.toNat).drop hi.toNat → k.toUInt64 < e.key >>> 32)

/-- **`ormap_span` returns the range of a map key.** On a sorted live
prefix, the two lower-bound searches (one, and `count`, for the greatest
map key) return the range of the entries whose high 32 bits are `k`, and
write nothing. -/
theorem ormap_span_spec (entries : Array Dotted) (count : UInt32) (k : UInt32)
    (hcount : count.toNat ≤ entries.size) (hs : EntriesSorted (entries.toList.take count.toNat))
    (fuel : Nat) (hf : count.toNat < fuel) :
    ∃ lo hi, ormap_span entries count k fuel = some (⟨lo, hi⟩, entries) ∧
      MapRange entries count k lo hi := by
  have hmono := sorted_keys entries count.toNat hcount hs
  obtain ⟨lo, hlow, hlo, l1, l2⟩ := lower_spec entries count (k.toUInt64 <<< 32) hmono fuel hf
  have hbelow : ∀ e, e ∈ (entries.toList.take count.toNat).take lo.toNat →
      e.key >>> 32 < k.toUInt64 := by
    intro e he'
    rw [List.take_take, Nat.min_eq_left hlo] at he'
    obtain ⟨p, hp, rfl⟩ := (mem_take_iff entries default lo.toNat (by omega) e).mp he'
    exact map_below k _ (l1 p hp)
  by_cases hk : k.toUInt64 = ORMAP_LOW
  · have hb : (k.toUInt64 != ORMAP_LOW) = false := by
      rw [Bool.eq_false_iff]; exact fun h => (bne_iff_ne.mp h) hk
    refine ⟨lo, count, ?_, hlo, Nat.le_refl _, hbelow, ?_, ?_⟩
    · unfold ormap_span
      simp only [hb, Bool.false_eq_true, ↓reduceIte, Option.pure_def, Option.bind_eq_bind,
        Option.bind_some, ormap_key_eq, ormapKey_zero, hlow]
    · intro e he'
      rw [← removed_eq _ _ _ count.toNat (Nat.le_refl _)] at he'
      obtain ⟨p, hp1, hp2, rfl⟩ :=
        (mem_slice_iff entries default lo.toNat count.toNat hcount e).mp he'
      exact map_mid_last k _ hk (l2 p hp1 hp2)
    · intro e he'
      rw [take_drop_self] at he'
      cases he'
  · have hb : (k.toUInt64 != ORMAP_LOW) = true := bne_iff_ne.mpr hk
    obtain ⟨hi, hlow2, hhi, u1, u2⟩ :=
      lower_spec entries count ((k.toUInt64 + 1) <<< 32) hmono fuel hf
    have hle : lo.toNat ≤ hi.toNat := by
      by_cases h : lo.toNat ≤ hi.toNat
      · exact h
      · exact (map_order k _ hk (l1 hi.toNat (by omega)) (u2 hi.toNat (Nat.le_refl _) (by omega))).elim
    refine ⟨lo, hi, ?_, hle, hhi, hbelow, ?_, ?_⟩
    · unfold ormap_span
      simp only [hb, ↓reduceIte, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
        ormap_key_eq, ormapKey_zero, hlow, hlow2]
    · intro e he'
      rw [← removed_eq _ _ _ count.toNat hhi] at he'
      obtain ⟨p, hp1, hp2, rfl⟩ :=
        (mem_slice_iff entries default lo.toNat hi.toNat (by omega) e).mp he'
      exact map_mid k _ hk (l2 p hp1 (by omega)) (u1 p hp2)
    · intro e he'
      rw [List.drop_take] at he'
      obtain ⟨p, hp1, hp2, rfl⟩ :=
        (mem_slice_iff entries default hi.toNat count.toNat hcount e).mp he'
      exact map_above k _ hk (u2 p hp1 hp2)

/-! ## `ormap_put_event` and its wrappers -/

theorem ormap_put_event_of_span (entries : Array Dotted) (count : UInt32) (vv : Array UInt64)
    (actor k value : UInt32) (dead : Array Dotted) (record : Bool) (lo hi : UInt32) (fuel : Nat)
    (he : entries.size < 2 ^ 32) (hcount : count.toNat ≤ entries.size)
    (hspan : ormap_span entries count k fuel = some (⟨lo, hi⟩, entries)) :
    ormap_put_event entries count vv actor k value dead record fuel =
      dots_assign entries count vv actor (ormapKey k value) lo hi dead record fuel := by
  unfold ormap_put_event
  simp only [shape_ok entries count he hcount, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind,
    hspan, ormap_key_eq, Option.bind_some, Option.pure_def]
  cases dots_assign entries count vv actor (ormapKey k value) lo hi dead record fuel <;> rfl

/-- **`ormap_put_event` is one `dots_assign`.** On a sorted live prefix,
`ormap_span` returns the range of `k` without writing, and the result is
that of `dots_assign` at that range under the packed key — whatever
`dots_assign` returns. -/
theorem ormap_put_event_eq (entries : Array Dotted) (count : UInt32) (vv : Array UInt64)
    (actor k value : UInt32) (dead : Array Dotted) (record : Bool)
    (he : entries.size < 2 ^ 32) (hcount : count.toNat ≤ entries.size)
    (hs : EntriesSorted (entries.toList.take count.toNat)) (fuel : Nat) (hf : count.toNat < fuel) :
    ∃ lo hi, MapRange entries count k lo hi ∧
      ormap_put_event entries count vv actor k value dead record fuel =
        dots_assign entries count vv actor (ormapKey k value) lo hi dead record fuel := by
  obtain ⟨lo, hi, hspan, hr⟩ := ormap_span_spec entries count k hcount hs fuel hf
  exact ⟨lo, hi, hr,
    ormap_put_event_of_span entries count vv actor k value dead record lo hi fuel he hcount hspan⟩

/-- **`ormap_put_event` refines the model.** On a state `dots_valid`
accepts, an actor of the vector with a sequence number left and a cloud
without a dot of `actor`: with room the call is `Ok`, the state after is
`assignState` at the range of `k`, satisfies `DotsChecked`, and denotes
the model's `put` under the actor's next dot, which was not in the
context. -/
theorem ormap_put_event_refines (entries : Array Dotted) (count : UInt32) (vv : Array UInt64)
    (cl : List UInt64) (actor k value : UInt32) (dead : Array Dotted) (record : Bool)
    (he : entries.size < 2 ^ 32) (hd : dead.size < 2 ^ 32) (hcount : count.toNat ≤ entries.size)
    (c : DotsChecked (liveOf entries count vv cl))
    (ha : actor.toNat < vv.size) (hv : vv.getD actor.toNat 0 < DOT_SEQ_MAX)
    (hcloud : ∀ d, d ∈ cl → dotActor d ≠ actor) (fuel : Nat) (hf : count.toNat + 1 < fuel) :
    ∃ lo hi, MapRange entries count k lo hi ∧
      (¬ AssignFull entries dead count lo hi record →
        ∃ out out_dead,
          ormap_put_event entries count vv actor k value dead record fuel =
            some (.Ok ⟨count + 1 - (hi - lo), ⟨ormapKey k value, nextDot vv actor⟩, true,
                if record then hi - lo else 0⟩,
              out, vv.setIfInBounds actor.toNat (vv.getD actor.toNat 0 + 1), out_dead) ∧
          out.size = entries.size ∧ out_dead.size = dead.size ∧
          liveOf out (count + 1 - (hi - lo))
              (vv.setIfInBounds actor.toNat (vv.getD actor.toNat 0 + 1)) cl =
            assignState (liveOf entries count vv cl) lo.toNat hi.toNat actor (ormapKey k value) ∧
          DotsChecked
            (assignState (liveOf entries count vv cl) lo.toNat hi.toNat actor (ormapKey k value)) ∧
          mapStore (dotsOf
              (assignState (liveOf entries count vv cl) lo.toNat hi.toNat actor (ormapKey k value))) =
            OrMap.put (mapStore (dotsOf (liveOf entries count vv cl))) k value
              (dotOf (nextDot vv actor)) ∧
          ¬ (dotsOf (liveOf entries count vv cl)).ctx (dotOf (nextDot vv actor))) := by
  obtain ⟨lo, hi, hr, heq⟩ := ormap_put_event_eq entries count vv actor k value dead record he
    hcount c.1.entries_sorted fuel (by omega)
  refine ⟨lo, hi, hr, fun hroom => ?_⟩
  obtain ⟨h1, h2, r1, r2, r3⟩ := hr
  obtain ⟨out, out_dead, heq', hosz, hdsz, hlive, hchk, hmodel, hfresh⟩ :=
    dots_assign_refines entries count vv cl actor (ormapKey k value) lo hi dead record
      (fun key => key >>> 32 = k.toUInt64) he hd h1 h2 hcount c ha hv hroom
      (fun e h => (dottedLess_iff _ _).mpr
        (Or.inl (UInt64.lt_iff_toNat_lt.mp (map_lt_key k value e.key (r1 e h)))))
      (fun e h => (dottedLess_iff _ _).mpr
        (Or.inl (UInt64.lt_iff_toNat_lt.mp (map_key_lt k value e.key (r3 e h)))))
      (fun e h hk => by have := r1 e h; rw [hk] at this; exact UInt64.lt_irrefl _ this) r2
      (fun e h hk => by have := r3 e h; rw [hk] at this; exact UInt64.lt_irrefl _ this)
      hcloud fuel hf
  refine ⟨out, out_dead, heq.trans heq', hosz, hdsz, hlive, hchk, ?_, hfresh⟩
  rw [hmodel]
  exact mapStore_assign _ k value _

theorem ormap_put_delta_eq (entries : Array Dotted) (count : UInt32) (vv : Array UInt64)
    (actor k value : UInt32) (dead : Array Dotted) (fuel : Nat) :
    ormap_put_delta entries count vv actor k value dead fuel =
      ormap_put_event entries count vv actor k value dead true fuel := by
  unfold ormap_put_delta
  simp only [Option.bind_eq_bind, Option.pure_def]
  cases ormap_put_event entries count vv actor k value dead true fuel <;> rfl

theorem ormap_put_eq (entries : Array Dotted) (count : UInt32) (vv : Array UInt64)
    (actor k value : UInt32) (fuel : Nat) :
    ormap_put entries count vv actor k value fuel =
      (ormap_put_event entries count vv actor k value (Array.replicate 1 default) false
        fuel).map (fun r => (deltaCount r.1, r.2.1, r.2.2.1)) := by
  unfold ormap_put
  simp only [Option.bind_eq_bind, Option.pure_def, delta_count]
  cases ormap_put_event entries count vv actor k value (Array.replicate 1 default) false fuel with
  | none => rfl
  | some r => obtain ⟨r1, e, v, s⟩ := r; cases r1 <;> rfl

/-- **`ormap_put_delta` is the model's `put`.** -/
theorem ormap_put_delta_refines (entries : Array Dotted) (count : UInt32) (vv : Array UInt64)
    (cl : List UInt64) (actor k value : UInt32) (dead : Array Dotted)
    (he : entries.size < 2 ^ 32) (hd : dead.size < 2 ^ 32) (hcount : count.toNat ≤ entries.size)
    (c : DotsChecked (liveOf entries count vv cl))
    (ha : actor.toNat < vv.size) (hv : vv.getD actor.toNat 0 < DOT_SEQ_MAX)
    (hcloud : ∀ d, d ∈ cl → dotActor d ≠ actor) (fuel : Nat) (hf : count.toNat + 1 < fuel) :
    ∃ lo hi, MapRange entries count k lo hi ∧
      (¬ AssignFull entries dead count lo hi true →
        ∃ out out_dead,
          ormap_put_delta entries count vv actor k value dead fuel =
            some (.Ok ⟨count + 1 - (hi - lo), ⟨ormapKey k value, nextDot vv actor⟩, true, hi - lo⟩,
              out, vv.setIfInBounds actor.toNat (vv.getD actor.toNat 0 + 1), out_dead) ∧
          liveOf out (count + 1 - (hi - lo))
              (vv.setIfInBounds actor.toNat (vv.getD actor.toNat 0 + 1)) cl =
            assignState (liveOf entries count vv cl) lo.toNat hi.toNat actor (ormapKey k value) ∧
          DotsChecked
            (assignState (liveOf entries count vv cl) lo.toNat hi.toNat actor (ormapKey k value)) ∧
          mapStore (dotsOf
              (assignState (liveOf entries count vv cl) lo.toNat hi.toNat actor (ormapKey k value))) =
            OrMap.put (mapStore (dotsOf (liveOf entries count vv cl))) k value
              (dotOf (nextDot vv actor))) := by
  obtain ⟨lo, hi, hr, hok⟩ := ormap_put_event_refines entries count vv cl actor k value dead true
    he hd hcount c ha hv hcloud fuel hf
  refine ⟨lo, hi, hr, fun hroom => ?_⟩
  obtain ⟨out, out_dead, heq, _, _, hlive, hchk, hmodel, _⟩ := hok hroom
  refine ⟨out, out_dead, ?_, hlive, hchk, hmodel⟩
  rw [ormap_put_delta_eq]
  exact heq

/-- **`ormap_put`**, the form without a delta: the same state, and the new
count as the result. -/
theorem ormap_put_refines (entries : Array Dotted) (count : UInt32) (vv : Array UInt64)
    (cl : List UInt64) (actor k value : UInt32)
    (he : entries.size < 2 ^ 32) (hcount : count.toNat ≤ entries.size)
    (c : DotsChecked (liveOf entries count vv cl))
    (ha : actor.toNat < vv.size) (hv : vv.getD actor.toNat 0 < DOT_SEQ_MAX)
    (hcloud : ∀ d, d ∈ cl → dotActor d ≠ actor) (fuel : Nat) (hf : count.toNat + 1 < fuel) :
    ∃ lo hi, MapRange entries count k lo hi ∧
      (¬ AssignFull entries (Array.replicate 1 default) count lo hi false →
        ∃ out,
          ormap_put entries count vv actor k value fuel =
            some (.Ok (count + 1 - (hi - lo)), out,
              vv.setIfInBounds actor.toNat (vv.getD actor.toNat 0 + 1)) ∧
          liveOf out (count + 1 - (hi - lo))
              (vv.setIfInBounds actor.toNat (vv.getD actor.toNat 0 + 1)) cl =
            assignState (liveOf entries count vv cl) lo.toNat hi.toNat actor (ormapKey k value) ∧
          DotsChecked
            (assignState (liveOf entries count vv cl) lo.toNat hi.toNat actor (ormapKey k value)) ∧
          mapStore (dotsOf
              (assignState (liveOf entries count vv cl) lo.toNat hi.toNat actor (ormapKey k value))) =
            OrMap.put (mapStore (dotsOf (liveOf entries count vv cl))) k value
              (dotOf (nextDot vv actor))) := by
  obtain ⟨lo, hi, hr, hok⟩ := ormap_put_event_refines entries count vv cl actor k value
    (Array.replicate 1 default) false he (by simp) hcount c ha hv hcloud fuel hf
  refine ⟨lo, hi, hr, fun hroom => ?_⟩
  obtain ⟨out, out_dead, heq, _, _, hlive, hchk, hmodel, _⟩ := hok hroom
  refine ⟨out, ?_, hlive, hchk, hmodel⟩
  rw [ormap_put_eq, heq]
  rfl

/-! ## `ormap_remove_delta` and `ormap_remove` -/

theorem ormap_remove_delta_of_span (entries : Array Dotted) (count : UInt32) (k : UInt32)
    (dead : Array Dotted) (lo hi : UInt32) (fuel : Nat)
    (he : entries.size < 2 ^ 32) (hcount : count.toNat ≤ entries.size)
    (hspan : ormap_span entries count k fuel = some (⟨lo, hi⟩, entries)) :
    ormap_remove_delta entries count k dead fuel =
      dots_clear entries count lo hi dead true fuel := by
  unfold ormap_remove_delta
  simp only [shape_ok entries count he hcount, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind,
    hspan, Option.bind_some, Option.pure_def]
  cases dots_clear entries count lo hi dead true fuel <;> rfl

theorem ormap_remove_of_span (entries : Array Dotted) (count : UInt32) (k : UInt32)
    (lo hi : UInt32) (fuel : Nat)
    (he : entries.size < 2 ^ 32) (hcount : count.toNat ≤ entries.size)
    (hspan : ormap_span entries count k fuel = some (⟨lo, hi⟩, entries)) :
    ormap_remove entries count k fuel =
      (dots_clear entries count lo hi (Array.replicate 1 default) false fuel).map
        (fun r => (deltaCount r.1, r.2.1)) := by
  unfold ormap_remove
  simp only [shape_ok entries count he hcount, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind,
    hspan, Option.bind_some, Option.pure_def, delta_count]
  cases dots_clear entries count lo hi (Array.replicate 1 default) false fuel with
  | none => rfl
  | some r => obtain ⟨r1, e, s⟩ := r; cases r1 <;> rfl

/-- **`ormap_remove_delta` is one `dots_clear`**, at the range of `k`, for
every outcome. -/
theorem ormap_remove_delta_eq (entries : Array Dotted) (count : UInt32) (k : UInt32)
    (dead : Array Dotted) (he : entries.size < 2 ^ 32) (hcount : count.toNat ≤ entries.size)
    (hs : EntriesSorted (entries.toList.take count.toNat)) (fuel : Nat) (hf : count.toNat < fuel) :
    ∃ lo hi, MapRange entries count k lo hi ∧
      ormap_remove_delta entries count k dead fuel =
        dots_clear entries count lo hi dead true fuel := by
  obtain ⟨lo, hi, hspan, hr⟩ := ormap_span_spec entries count k hcount hs fuel hf
  exact ⟨lo, hi, hr, ormap_remove_delta_of_span entries count k dead lo hi fuel he hcount hspan⟩

/-- **`ormap_remove_delta` is the model's `remove`.** With room in `dead`
for the entries of `k`: `Ok`, and the state after denotes `OrMap.remove`. -/
theorem ormap_remove_delta_refines (entries : Array Dotted) (count : UInt32) (vv : Array UInt64)
    (cl : List UInt64) (k : UInt32) (dead : Array Dotted)
    (he : entries.size < 2 ^ 32) (hd : dead.size < 2 ^ 32) (hcount : count.toNat ≤ entries.size)
    (c : DotsChecked (liveOf entries count vv cl)) (fuel : Nat) (hf : count.toNat + 1 < fuel) :
    ∃ lo hi, MapRange entries count k lo hi ∧
      (¬ dead.size < hi.toNat - lo.toNat →
        ∃ out out_dead,
          ormap_remove_delta entries count k dead fuel =
            some (.Ok ⟨count - (hi - lo), ⟨0, 0⟩, false, hi - lo⟩, out, out_dead) ∧
          liveOf out (count - (hi - lo)) vv cl =
            clearState (liveOf entries count vv cl) lo.toNat hi.toNat ∧
          DotsChecked (clearState (liveOf entries count vv cl) lo.toNat hi.toNat) ∧
          mapStore (dotsOf (clearState (liveOf entries count vv cl) lo.toNat hi.toNat)) =
            OrMap.remove (mapStore (dotsOf (liveOf entries count vv cl))) k) := by
  obtain ⟨lo, hi, hspan, hr⟩ :=
    ormap_span_spec entries count k hcount c.1.entries_sorted fuel (by omega)
  refine ⟨lo, hi, hr, fun hroom => ?_⟩
  obtain ⟨h1, h2, r1, r2, r3⟩ := hr
  obtain ⟨out, out_dead, heq, _, _, hlive, hchk, hmodel⟩ :=
    dots_clear_refines entries count vv cl lo hi dead true (fun key => key >>> 32 = k.toUInt64) he
      hd h1 h2 hcount c (fun h => hroom h.2)
      (fun e h hk => by have := r1 e h; rw [hk] at this; exact UInt64.lt_irrefl _ this) r2
      (fun e h hk => by have := r3 e h; rw [hk] at this; exact UInt64.lt_irrefl _ this) fuel hf
  refine ⟨out, out_dead, ?_, hlive, hchk, ?_⟩
  · rw [ormap_remove_delta_of_span entries count k dead lo hi fuel he hcount hspan]
    exact heq
  · rw [hmodel]
    exact mapStore_clear _ k

/-- **`ormap_remove`**, the form without a delta: it always succeeds on a
state `dots_valid` accepts. -/
theorem ormap_remove_refines (entries : Array Dotted) (count : UInt32) (vv : Array UInt64)
    (cl : List UInt64) (k : UInt32)
    (he : entries.size < 2 ^ 32) (hcount : count.toNat ≤ entries.size)
    (c : DotsChecked (liveOf entries count vv cl)) (fuel : Nat) (hf : count.toNat + 1 < fuel) :
    ∃ lo hi out, MapRange entries count k lo hi ∧
      ormap_remove entries count k fuel = some (.Ok (count - (hi - lo)), out) ∧
      liveOf out (count - (hi - lo)) vv cl =
        clearState (liveOf entries count vv cl) lo.toNat hi.toNat ∧
      DotsChecked (clearState (liveOf entries count vv cl) lo.toNat hi.toNat) ∧
      mapStore (dotsOf (clearState (liveOf entries count vv cl) lo.toNat hi.toNat)) =
        OrMap.remove (mapStore (dotsOf (liveOf entries count vv cl))) k := by
  obtain ⟨lo, hi, hspan, hr⟩ :=
    ormap_span_spec entries count k hcount c.1.entries_sorted fuel (by omega)
  have hr' := hr
  obtain ⟨h1, h2, r1, r2, r3⟩ := hr
  obtain ⟨out, out_dead, heq, _, _, hlive, hchk, hmodel⟩ :=
    dots_clear_refines entries count vv cl lo hi (Array.replicate 1 default) false
      (fun key => key >>> 32 = k.toUInt64) he (by simp) h1 h2 hcount c
      (fun h => Bool.noConfusion h.1)
      (fun e h hk => by have := r1 e h; rw [hk] at this; exact UInt64.lt_irrefl _ this) r2
      (fun e h hk => by have := r3 e h; rw [hk] at this; exact UInt64.lt_irrefl _ this) fuel hf
  refine ⟨lo, hi, out, hr', ?_, hlive, hchk, ?_⟩
  · rw [ormap_remove_of_span entries count k lo hi fuel he hcount hspan, heq]
    rfl
  · rw [hmodel]
    exact mapStore_clear _ k

/-! ## The delta-mutator law, wrapper by wrapper

`dots_assign_eq_apply_delta` and `dots_clear_eq_apply_delta` restated for
each public function that returns a delta: applying the returned delta to
the state the function started from, with `dots_apply_delta`, leaves the
state the function left. Beyond the hypotheses of the refinement theorems:
a state in which a dot is attached to one key (`DotsFunctional`), the cloud
as a span, and a count below `2 ^ 32 - 1`. -/

/-- The conclusion of the law: `dots_apply_delta`, on the state before and
the delta — `has_live`, `live`, and the first `n` entries of `out_dead` as
the span `dv` — returns `Ok` and leaves the live state `(out, count', vv')`
over the same cloud. -/
def DeltaLaw (entries : Array Dotted) (count cc : UInt32) (vv cloud : Array UInt64)
    (has_live : Bool) (live : Dotted) (out_dead : Array Dotted) (n : Nat) (out : Array Dotted)
    (count' : UInt32) (vv' : Array UInt64) (fuel : Nat) : Prop :=
  ∀ dv : Array Dotted, dv.toList = out_dead.toList.take n →
    ∃ sz out₂ vv₂ cloud₂,
      dots_apply_delta entries ⟨count, cc⟩ vv cloud has_live live dv fuel =
        some (.Ok sz, out₂, vv₂, cloud₂) ∧
      liveOf out₂ sz.count vv₂ (cloud₂.toList.take sz.cloud.toNat) =
        liveOf out count' vv' (cloud.toList.take cc.toNat)

/-- **The law for `rwset_event`** with a recorded delta. -/
theorem rwset_event_delta_law (entries : Array Dotted) (count : UInt32) (vv cloud : Array UInt64)
    (cc : UInt32) (actor : UInt32) (elem : UInt64) (b : Bool) (dead : Array Dotted)
    (he : entries.size < 2 ^ 32) (hd : dead.size < 2 ^ 32) (hc : cloud.size < 2 ^ 32)
    (hcount : count.toNat ≤ entries.size) (hcc : cc.toNat ≤ cloud.size)
    (hsmall : count.toNat + 1 < 2 ^ 32)
    (c : DotsChecked (liveOf entries count vv (cloud.toList.take cc.toNat)))
    (hfun : DotsFunctional (liveOf entries count vv (cloud.toList.take cc.toNat)))
    (helem : elem ≤ I64_MAX_U64)
    (ha : actor.toNat < vv.size) (hv : vv.getD actor.toNat 0 < DOT_SEQ_MAX)
    (hcloud : ∀ d, d ∈ cloud.toList.take cc.toNat → dotActor d ≠ actor)
    (fuel : Nat) (hf : count.toNat + entries.size + cloud.size + 3 < fuel) :
    ∃ lo hi, RwRange entries count elem lo hi ∧
      (¬ AssignFull entries dead count lo hi true →
        ∃ out out_dead,
          rwset_event entries count vv actor elem (polBit b) dead true fuel =
            some (.Ok ⟨count + 1 - (hi - lo), ⟨rwKey elem b, nextDot vv actor⟩, true, hi - lo⟩,
              out, vv.setIfInBounds actor.toNat (vv.getD actor.toNat 0 + 1), out_dead) ∧
          DeltaLaw entries count cc vv cloud true ⟨rwKey elem b, nextDot vv actor⟩ out_dead
            (hi.toNat - lo.toNat) out (count + 1 - (hi - lo))
            (vv.setIfInBounds actor.toNat (vv.getD actor.toNat 0 + 1)) fuel) := by
  obtain ⟨lo, hi, hr, heq⟩ := rwset_event_eq entries count vv actor elem b dead true he hcount
    c.1.entries_sorted helem fuel (by omega)
  refine ⟨lo, hi, hr, fun hroom => ?_⟩
  obtain ⟨h1, h2, r1, r2, r3⟩ := hr
  obtain ⟨out, out_dead, heq', hlaw⟩ :=
    dots_assign_eq_apply_delta entries count vv cloud cc actor (rwKey elem b) lo hi dead
      (fun k => k >>> 1 = elem) he hd hc h1 h2 hcount hcc (by omega) c hfun ha hv hroom
      (fun e h => (dottedLess_iff _ _).mpr
        (Or.inl (UInt64.lt_iff_toNat_lt.mp (rw_below elem e.key b (r1 e h)).2)))
      (fun e h => (dottedLess_iff _ _).mpr
        (Or.inl (UInt64.lt_iff_toNat_lt.mp (rw_above elem e.key b (r3 e h)).2)))
      (fun e h => (rw_below elem e.key b (r1 e h)).1) r2
      (fun e h => (rw_above elem e.key b (r3 e h)).1) hcloud fuel (by omega)
  exact ⟨out, out_dead, heq.trans heq', hlaw⟩

/-- **The law for `rwset_add_delta`.** -/
theorem rwset_add_delta_law (entries : Array Dotted) (count : UInt32) (vv cloud : Array UInt64)
    (cc : UInt32) (actor : UInt32) (elem : UInt64) (dead : Array Dotted)
    (he : entries.size < 2 ^ 32) (hd : dead.size < 2 ^ 32) (hc : cloud.size < 2 ^ 32)
    (hcount : count.toNat ≤ entries.size) (hcc : cc.toNat ≤ cloud.size)
    (hsmall : count.toNat + 1 < 2 ^ 32)
    (c : DotsChecked (liveOf entries count vv (cloud.toList.take cc.toNat)))
    (hfun : DotsFunctional (liveOf entries count vv (cloud.toList.take cc.toNat)))
    (helem : elem ≤ I64_MAX_U64)
    (ha : actor.toNat < vv.size) (hv : vv.getD actor.toNat 0 < DOT_SEQ_MAX)
    (hcloud : ∀ d, d ∈ cloud.toList.take cc.toNat → dotActor d ≠ actor)
    (fuel : Nat) (hf : count.toNat + entries.size + cloud.size + 3 < fuel) :
    ∃ lo hi, RwRange entries count elem lo hi ∧
      (¬ AssignFull entries dead count lo hi true →
        ∃ out out_dead,
          rwset_add_delta entries count vv actor elem dead fuel =
            some (.Ok ⟨count + 1 - (hi - lo), ⟨rwKey elem true, nextDot vv actor⟩, true, hi - lo⟩,
              out, vv.setIfInBounds actor.toNat (vv.getD actor.toNat 0 + 1), out_dead) ∧
          DeltaLaw entries count cc vv cloud true ⟨rwKey elem true, nextDot vv actor⟩ out_dead
            (hi.toNat - lo.toNat) out (count + 1 - (hi - lo))
            (vv.setIfInBounds actor.toNat (vv.getD actor.toNat 0 + 1)) fuel) := by
  rw [rwset_add_delta_eq]
  exact rwset_event_delta_law entries count vv cloud cc actor elem true dead he hd hc hcount hcc
    hsmall c hfun helem ha hv hcloud fuel hf

/-- **The law for `rwset_remove_delta`.** -/
theorem rwset_remove_delta_law (entries : Array Dotted) (count : UInt32) (vv cloud : Array UInt64)
    (cc : UInt32) (actor : UInt32) (elem : UInt64) (dead : Array Dotted)
    (he : entries.size < 2 ^ 32) (hd : dead.size < 2 ^ 32) (hc : cloud.size < 2 ^ 32)
    (hcount : count.toNat ≤ entries.size) (hcc : cc.toNat ≤ cloud.size)
    (hsmall : count.toNat + 1 < 2 ^ 32)
    (c : DotsChecked (liveOf entries count vv (cloud.toList.take cc.toNat)))
    (hfun : DotsFunctional (liveOf entries count vv (cloud.toList.take cc.toNat)))
    (helem : elem ≤ I64_MAX_U64)
    (ha : actor.toNat < vv.size) (hv : vv.getD actor.toNat 0 < DOT_SEQ_MAX)
    (hcloud : ∀ d, d ∈ cloud.toList.take cc.toNat → dotActor d ≠ actor)
    (fuel : Nat) (hf : count.toNat + entries.size + cloud.size + 3 < fuel) :
    ∃ lo hi, RwRange entries count elem lo hi ∧
      (¬ AssignFull entries dead count lo hi true →
        ∃ out out_dead,
          rwset_remove_delta entries count vv actor elem dead fuel =
            some (.Ok ⟨count + 1 - (hi - lo), ⟨rwKey elem false, nextDot vv actor⟩, true, hi - lo⟩,
              out, vv.setIfInBounds actor.toNat (vv.getD actor.toNat 0 + 1), out_dead) ∧
          DeltaLaw entries count cc vv cloud true ⟨rwKey elem false, nextDot vv actor⟩ out_dead
            (hi.toNat - lo.toNat) out (count + 1 - (hi - lo))
            (vv.setIfInBounds actor.toNat (vv.getD actor.toNat 0 + 1)) fuel) := by
  rw [rwset_remove_delta_eq]
  exact rwset_event_delta_law entries count vv cloud cc actor elem false dead he hd hc hcount hcc
    hsmall c hfun helem ha hv hcloud fuel hf

/-- **The law for `ormap_put_delta`.** -/
theorem ormap_put_delta_law (entries : Array Dotted) (count : UInt32) (vv cloud : Array UInt64)
    (cc : UInt32) (actor k value : UInt32) (dead : Array Dotted)
    (he : entries.size < 2 ^ 32) (hd : dead.size < 2 ^ 32) (hc : cloud.size < 2 ^ 32)
    (hcount : count.toNat ≤ entries.size) (hcc : cc.toNat ≤ cloud.size)
    (hsmall : count.toNat + 1 < 2 ^ 32)
    (c : DotsChecked (liveOf entries count vv (cloud.toList.take cc.toNat)))
    (hfun : DotsFunctional (liveOf entries count vv (cloud.toList.take cc.toNat)))
    (ha : actor.toNat < vv.size) (hv : vv.getD actor.toNat 0 < DOT_SEQ_MAX)
    (hcloud : ∀ d, d ∈ cloud.toList.take cc.toNat → dotActor d ≠ actor)
    (fuel : Nat) (hf : count.toNat + entries.size + cloud.size + 3 < fuel) :
    ∃ lo hi, MapRange entries count k lo hi ∧
      (¬ AssignFull entries dead count lo hi true →
        ∃ out out_dead,
          ormap_put_delta entries count vv actor k value dead fuel =
            some (.Ok ⟨count + 1 - (hi - lo), ⟨ormapKey k value, nextDot vv actor⟩, true, hi - lo⟩,
              out, vv.setIfInBounds actor.toNat (vv.getD actor.toNat 0 + 1), out_dead) ∧
          DeltaLaw entries count cc vv cloud true ⟨ormapKey k value, nextDot vv actor⟩ out_dead
            (hi.toNat - lo.toNat) out (count + 1 - (hi - lo))
            (vv.setIfInBounds actor.toNat (vv.getD actor.toNat 0 + 1)) fuel) := by
  obtain ⟨lo, hi, hr, heq⟩ := ormap_put_event_eq entries count vv actor k value dead true he
    hcount c.1.entries_sorted fuel (by omega)
  refine ⟨lo, hi, hr, fun hroom => ?_⟩
  obtain ⟨h1, h2, r1, r2, r3⟩ := hr
  obtain ⟨out, out_dead, heq', hlaw⟩ :=
    dots_assign_eq_apply_delta entries count vv cloud cc actor (ormapKey k value) lo hi dead
      (fun key => key >>> 32 = k.toUInt64) he hd hc h1 h2 hcount hcc (by omega) c hfun ha hv hroom
      (fun e h => (dottedLess_iff _ _).mpr
        (Or.inl (UInt64.lt_iff_toNat_lt.mp (map_lt_key k value e.key (r1 e h)))))
      (fun e h => (dottedLess_iff _ _).mpr
        (Or.inl (UInt64.lt_iff_toNat_lt.mp (map_key_lt k value e.key (r3 e h)))))
      (fun e h hk => by have := r1 e h; rw [hk] at this; exact UInt64.lt_irrefl _ this) r2
      (fun e h hk => by have := r3 e h; rw [hk] at this; exact UInt64.lt_irrefl _ this)
      hcloud fuel (by omega)
  refine ⟨out, out_dead, ?_, hlaw⟩
  rw [ormap_put_delta_eq]
  exact heq.trans heq'

/-- **The law for `ormap_remove_delta`.** The delta has no live entry;
`live` is whatever the caller passes with `has_live = false`. -/
theorem ormap_remove_delta_law (entries : Array Dotted) (count : UInt32) (vv cloud : Array UInt64)
    (cc : UInt32) (k : UInt32) (dead : Array Dotted)
    (he : entries.size < 2 ^ 32) (hd : dead.size < 2 ^ 32) (hc : cloud.size < 2 ^ 32)
    (hcount : count.toNat ≤ entries.size) (hcc : cc.toNat ≤ cloud.size)
    (hsmall : count.toNat + 1 < 2 ^ 32)
    (c : DotsChecked (liveOf entries count vv (cloud.toList.take cc.toNat)))
    (hfun : DotsFunctional (liveOf entries count vv (cloud.toList.take cc.toNat)))
    (live : Dotted) (fuel : Nat) (hf : count.toNat + entries.size + cloud.size + 3 < fuel) :
    ∃ lo hi, MapRange entries count k lo hi ∧
      (¬ dead.size < hi.toNat - lo.toNat →
        ∃ out out_dead,
          ormap_remove_delta entries count k dead fuel =
            some (.Ok ⟨count - (hi - lo), ⟨0, 0⟩, false, hi - lo⟩, out, out_dead) ∧
          DeltaLaw entries count cc vv cloud false live out_dead (hi.toNat - lo.toNat) out
            (count - (hi - lo)) vv fuel) := by
  obtain ⟨lo, hi, hspan, hr⟩ :=
    ormap_span_spec entries count k hcount c.1.entries_sorted fuel (by omega)
  refine ⟨lo, hi, hr, fun hroom => ?_⟩
  obtain ⟨h1, h2, r1, r2, r3⟩ := hr
  obtain ⟨out, out_dead, heq, hlaw⟩ :=
    dots_clear_eq_apply_delta entries count vv cloud cc lo hi dead
      (fun key => key >>> 32 = k.toUInt64) he hd hc h1 h2 hcount hcc (by omega) c hfun hroom
      (fun e h hk => by have := r1 e h; rw [hk] at this; exact UInt64.lt_irrefl _ this) r2
      (fun e h hk => by have := r3 e h; rw [hk] at this; exact UInt64.lt_irrefl _ this)
      live fuel (by omega)
  refine ⟨out, out_dead, ?_, hlaw⟩
  rw [ormap_remove_delta_of_span entries count k dead lo hi fuel he hcount hspan]
  exact heq

/-- **The law for `awset_add_delta`.** -/
theorem awset_add_delta_law (entries : Array Dotted) (count : UInt32) (vv cloud : Array UInt64)
    (cc : UInt32) (actor : UInt32) (key : UInt64) (dead : Array Dotted)
    (he : entries.size < 2 ^ 32) (hd : dead.size < 2 ^ 32) (hc : cloud.size < 2 ^ 32)
    (hcount : count.toNat ≤ entries.size) (hcc : cc.toNat ≤ cloud.size)
    (hsmall : count.toNat + 1 < 2 ^ 32)
    (c : DotsChecked (liveOf entries count vv (cloud.toList.take cc.toNat)))
    (hfun : DotsFunctional (liveOf entries count vv (cloud.toList.take cc.toNat)))
    (ha : actor.toNat < vv.size) (hv : vv.getD actor.toNat 0 < DOT_SEQ_MAX)
    (hcloud : ∀ d, d ∈ cloud.toList.take cc.toNat → dotActor d ≠ actor)
    (fuel : Nat) (hf : count.toNat + entries.size + cloud.size + 3 < fuel) :
    ∃ lo hi, lo.toNat ≤ hi.toNat ∧ hi.toNat ≤ count.toNat ∧
      (¬ AssignFull entries dead count lo hi true →
        ∃ out out_dead,
          awset_add_delta entries count vv actor key dead fuel =
            some (.Ok ⟨count + 1 - (hi - lo), ⟨key, nextDot vv actor⟩, true, hi - lo⟩,
              out, vv.setIfInBounds actor.toNat (vv.getD actor.toNat 0 + 1), out_dead) ∧
          DeltaLaw entries count cc vv cloud true ⟨key, nextDot vv actor⟩ out_dead
            (hi.toNat - lo.toNat) out (count + 1 - (hi - lo))
            (vv.setIfInBounds actor.toNat (vv.getD actor.toNat 0 + 1)) fuel) := by
  obtain ⟨lo, hi, hlow, hup, h1, h2, r1, r2, r3⟩ := key_range entries count key hcount
    c.1.entries_sorted fuel (by omega)
  refine ⟨lo, hi, h1, h2, fun hroom => ?_⟩
  obtain ⟨out, out_dead, heq, hlaw⟩ :=
    dots_assign_eq_apply_delta entries count vv cloud cc actor key lo hi dead (· = key) he hd hc
      h1 h2 hcount hcc (by omega) c hfun ha hv hroom
      (fun e h => (dottedLess_iff _ _).mpr (Or.inl (UInt64.lt_iff_toNat_lt.mp (r1 e h))))
      (fun e h => (dottedLess_iff _ _).mpr (Or.inl (UInt64.lt_iff_toNat_lt.mp (r3 e h))))
      (fun e h hk => UInt64.lt_irrefl key (hk ▸ r1 e h)) r2
      (fun e h hk => UInt64.lt_irrefl key (hk ▸ r3 e h)) hcloud fuel (by omega)
  refine ⟨out, out_dead, ?_, hlaw⟩
  unfold awset_add_delta
  simp only [shape_ok entries count he hcount, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind,
    hlow, hup, heq, Option.bind_some, Option.pure_def]

/-- **The law for `awset_remove_delta`.** -/
theorem awset_remove_delta_law (entries : Array Dotted) (count : UInt32) (vv cloud : Array UInt64)
    (cc : UInt32) (key : UInt64) (dead : Array Dotted)
    (he : entries.size < 2 ^ 32) (hd : dead.size < 2 ^ 32) (hc : cloud.size < 2 ^ 32)
    (hcount : count.toNat ≤ entries.size) (hcc : cc.toNat ≤ cloud.size)
    (hsmall : count.toNat + 1 < 2 ^ 32)
    (c : DotsChecked (liveOf entries count vv (cloud.toList.take cc.toNat)))
    (hfun : DotsFunctional (liveOf entries count vv (cloud.toList.take cc.toNat)))
    (live : Dotted) (fuel : Nat) (hf : count.toNat + entries.size + cloud.size + 3 < fuel) :
    ∃ lo hi, lo.toNat ≤ hi.toNat ∧ hi.toNat ≤ count.toNat ∧
      (¬ dead.size < hi.toNat - lo.toNat →
        ∃ out out_dead,
          awset_remove_delta entries count key dead fuel =
            some (.Ok ⟨count - (hi - lo), ⟨0, 0⟩, false, hi - lo⟩, out, out_dead) ∧
          DeltaLaw entries count cc vv cloud false live out_dead (hi.toNat - lo.toNat) out
            (count - (hi - lo)) vv fuel) := by
  obtain ⟨lo, hi, hlow, hup, h1, h2, r1, r2, r3⟩ := key_range entries count key hcount
    c.1.entries_sorted fuel (by omega)
  refine ⟨lo, hi, h1, h2, fun hroom => ?_⟩
  obtain ⟨out, out_dead, heq, hlaw⟩ :=
    dots_clear_eq_apply_delta entries count vv cloud cc lo hi dead (· = key) he hd hc h1 h2 hcount
      hcc (by omega) c hfun hroom
      (fun e h hk => UInt64.lt_irrefl key (hk ▸ r1 e h)) r2
      (fun e h hk => UInt64.lt_irrefl key (hk ▸ r3 e h)) live fuel (by omega)
  refine ⟨out, out_dead, ?_, hlaw⟩
  unfold awset_remove_delta
  simp only [shape_ok entries count he hcount, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind,
    hlow, hup, heq, Option.bind_some, Option.pure_def]

/-- **The law for `mvreg_write_delta`.** -/
theorem mvreg_write_delta_law (entries : Array Dotted) (count : UInt32) (vv cloud : Array UInt64)
    (cc : UInt32) (actor : UInt32) (value : UInt64) (dead : Array Dotted)
    (he : entries.size < 2 ^ 32) (hd : dead.size < 2 ^ 32) (hc : cloud.size < 2 ^ 32)
    (hcount : count.toNat ≤ entries.size) (hcc : cc.toNat ≤ cloud.size)
    (hsmall : count.toNat + 1 < 2 ^ 32)
    (c : DotsChecked (liveOf entries count vv (cloud.toList.take cc.toNat)))
    (hfun : DotsFunctional (liveOf entries count vv (cloud.toList.take cc.toNat)))
    (ha : actor.toNat < vv.size) (hv : vv.getD actor.toNat 0 < DOT_SEQ_MAX)
    (hroom : ¬ AssignFull entries dead count 0 count true)
    (hcloud : ∀ d, d ∈ cloud.toList.take cc.toNat → dotActor d ≠ actor)
    (fuel : Nat) (hf : count.toNat + entries.size + cloud.size + 3 < fuel) :
    ∃ out out_dead,
      mvreg_write_delta entries count vv actor value dead fuel =
        some (.Ok ⟨count + 1 - (count - 0), ⟨value, nextDot vv actor⟩, true, count - 0⟩,
          out, vv.setIfInBounds actor.toNat (vv.getD actor.toNat 0 + 1), out_dead) ∧
      DeltaLaw entries count cc vv cloud true ⟨value, nextDot vv actor⟩ out_dead
        (count.toNat - (0 : UInt32).toNat) out (count + 1 - (count - 0))
        (vv.setIfInBounds actor.toNat (vv.getD actor.toNat 0 + 1)) fuel := by
  have hz : (0 : UInt32).toNat = 0 := rfl
  obtain ⟨out, out_dead, heq, hlaw⟩ :=
    dots_assign_eq_apply_delta entries count vv cloud cc actor value 0 count dead (fun _ => True)
      he hd hc (by rw [hz]; omega) (Nat.le_refl _) hcount hcc (by rw [hz]; omega) c hfun ha hv hroom
      (fun e h => by rw [hz, List.take_zero] at h; cases h)
      (fun e h => by rw [take_drop_self] at h; cases h)
      (fun e h => by rw [hz, List.take_zero] at h; cases h)
      (fun _ _ => trivial)
      (fun e h => by rw [take_drop_self] at h; cases h)
      hcloud fuel (by rw [hz]; omega)
  refine ⟨out, out_dead, ?_, hlaw⟩
  unfold mvreg_write_delta
  simp only [shape_ok entries count he hcount, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind,
    heq, Option.bind_some, Option.pure_def]

end WrapperRefinement

end Oak.Stdlib.Crdt
