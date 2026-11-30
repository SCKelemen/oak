import Oak.Stdlib.IntrusiveListMerge

/-!
# Oak.Stdlib.IntrusiveListSort — `list_is_sorted` and `list_sort` on the extraction

## What is proved

- `list_is_sorted_spec`: for every hook array whose size fits `u32`, every
  keys array and every list whose `next` walk from the sentinel visits the
  in-range hooks `xs` and returns (the `prev` links are not read), with
  fuel above the length plus one: `list_is_sorted` returns the hook array
  unchanged and answers `true` exactly when the keys are non-decreasing
  along `xs` (`Sorted` of `IntrusiveListMerge.lean`). A key read out of
  range is the default 0 of the extraction (the compiled code traps there
  instead).
-/

namespace Oak.Stdlib.Intrusive.ListSort

open Oak.Stdlib.IntrusiveRing
open Oak.Stdlib.Intrusive
open Oak.Stdlib.Intrusive.ListLoops
open Oak.Stdlib.Intrusive.ListMerge

/-! ## `list_is_sorted` -/

theorem sorted_cons_cons (key : Nat → UInt64) (x y : Nat) (r : List Nat) :
    Sorted key (x :: y :: r) ↔ key x ≤ key y ∧ Sorted key (y :: r) := by
  constructor
  · intro h
    have h' := List.pairwise_cons.mp h
    exact ⟨h'.1 y (by simp), h'.2⟩
  · rintro ⟨h1, h2⟩
    refine List.pairwise_cons.mpr ⟨fun z hz => ?_, h2⟩
    rcases List.mem_cons.mp hz with e | e
    · rw [e]
      exact h1
    · exact UInt64.le_trans h1 ((List.pairwise_cons.mp h2).1 z e)

/-- One iteration of the loop of `list_is_sorted`. -/
theorem sorted_eq (links : Array Link) (keys : Array UInt64) (s bound : UInt32) (ok : Bool)
    (i steps : UInt32) (fuel : Nat) :
    list_is_sorted.loop1 links keys s bound ok i steps (fuel + 1) =
      if ok = true ∧ i ≠ s ∧ steps < bound then
        list_is_sorted.loop1 links keys s bound
          (if (links.getD i.toNat default).next ≠ s ∧
              keyOf keys (links.getD i.toNat default).next.toNat < keyOf keys i.toNat
            then false else ok)
          (links.getD i.toNat default).next (steps + 1) fuel
      else some (ok, i, steps) := by
  rw [list_is_sorted.loop1]
  dsimp only
  generalize (links.getD i.toNat default).next = nx
  cases ok
  · simp
  · by_cases h1 : i = s
    · simp [h1]
    · by_cases h2 : steps < bound
      · by_cases h3 : nx = s
        · simp [h1, h2, h3]
        · by_cases h4 : keyOf keys nx.toNat < keyOf keys i.toNat
          · have h4' := h4
            simp [keyOf] at h4'
            simp [h1, h2, h3, h4, h4']
          · have h4' := h4
            simp [keyOf] at h4'
            simp [h1, h2, h3, h4, UInt64.not_lt.mpr h4']
      · simp [h1, h2]

theorem sorted_loop (links : Array Link) (keys : Array UInt64) (s bound : UInt32)
    (hb : bound.toNat = links.size) :
    ∀ (ys : List Nat) (x : Nat) (i steps : UInt32) (fuel : Nat),
    i.toNat = x → Chain (nextOf links) x ys → nextOf links (lastOf x ys) = s.toNat →
    s.toNat ∉ x :: ys → steps.toNat + ys.length + 1 ≤ links.size → ys.length + 1 < fuel →
    ∃ ok i' st', list_is_sorted.loop1 links keys s bound true i steps fuel = some (ok, i', st') ∧
      (ok = true ↔ Sorted (keyOf keys) (x :: ys)) := by
  intro ys
  induction ys with
  | nil =>
    intro x i steps fuel hi _ hclose hs hc hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 2 := ⟨fuel - 2, by simp at hf; omega⟩
    have hne : i ≠ s := fun e => hs (by rw [← hi, e]; simp)
    have hbl := UInt32.toNat_lt bound
    have hlt : steps < bound := UInt32.lt_iff_toNat_lt.mpr (by rw [hb]; simp at hc; omega)
    have hnx : (links.getD i.toNat default).next = s :=
      UInt32.toNat_inj.mp (by rw [hi]; exact hclose)
    refine ⟨true, s, steps + 1, ?_, by simp [Sorted]⟩
    rw [sorted_eq, if_pos ⟨rfl, hne, hlt⟩, hnx, if_neg (fun hc => hc.1 rfl), sorted_eq,
      if_neg (fun hc => hc.2.1 rfl)]
  | cons y ys ih =>
    intro x i steps fuel hi hch hclose hs hc hf
    simp only [List.length_cons] at hc hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 2 := ⟨fuel - 2, by omega⟩
    have hne : i ≠ s := fun e => hs (by rw [← hi, e]; simp)
    have hbl := UInt32.toNat_lt bound
    have hlt : steps < bound := UInt32.lt_iff_toNat_lt.mpr (by rw [hb]; omega)
    have hny : (links.getD i.toNat default).next.toNat = y := by rw [hi]; exact hch.1
    have hnes : (links.getD i.toNat default).next ≠ s := fun e => hs (by rw [← hny, e]; simp)
    have hc1 : (steps + 1).toNat = steps.toNat + 1 := by
      have h1 : (1 : UInt32).toNat = 1 := rfl
      rw [UInt32.toNat_add, h1]
      exact Nat.mod_eq_of_lt (by omega)
    rw [sorted_eq, if_pos ⟨rfl, hne, hlt⟩, sorted_cons_cons]
    by_cases hk : keyOf keys (links.getD i.toNat default).next.toNat < keyOf keys i.toNat
    · rw [if_pos ⟨hnes, hk⟩, sorted_eq, if_neg (fun hc => by simp at hc)]
      refine ⟨false, _, _, rfl, ?_⟩
      rw [hny, hi] at hk
      simp only [Bool.false_eq_true, false_iff]
      exact fun hc => UInt64.not_lt.mpr hc.1 hk
    · rw [if_neg (fun hc => hk hc.2)]
      obtain ⟨ok, i', st', e, hok⟩ := ih y (links.getD i.toNat default).next (steps + 1) (f + 1)
        hny hch.2 (by simpa using hclose) (fun hm => hs (List.mem_cons_of_mem _ hm))
        (by rw [hc1]; omega) (by omega)
      refine ⟨ok, i', st', e, ?_⟩
      rw [hny, hi] at hk
      rw [hok]
      exact ⟨fun h => ⟨UInt64.not_lt.mp hk, h⟩, fun h => h.2⟩

/-- **`list_is_sorted` decides sortedness.** For every hook array whose
size fits `u32`, every keys array and every list whose `next` walk visits
the in-range hooks `xs` and returns, with fuel above the length plus one:
the call returns the hook array unchanged and answers `true` exactly when
the keys are non-decreasing along `xs`. -/
theorem list_is_sorted_spec {links : Array Link} (hsz : links.size < 4294967296)
    (keys : Array UInt64) {s : UInt32} {xs : List Nat} (hs : s.toNat < links.size)
    (hl : ListAt links s.toNat xs) (hlt : ∀ x, x ∈ xs → x < links.size) (fuel : Nat)
    (hf : xs.length + 1 < fuel) :
    ∃ b, list_is_sorted links keys s fuel = some (b, links) ∧
      (b = true ↔ Sorted (keyOf keys) xs) := by
  have hlen := length_le_of_bounded links.size (s.toNat :: xs) (IsList.nodup_cons hl)
    (fun j hj => by
      rcases List.mem_cons.mp hj with e | e
      · exact e ▸ hs
      · exact hlt j e)
  simp only [List.length_cons] at hlen
  have hb : links.size.toUInt32.toNat = links.size := by
    rw [Nat.toUInt32, UInt32.toNat_ofNat']
    exact Nat.mod_eq_of_lt hsz
  have z0 : (0 : UInt32).toNat = 0 := rfl
  cases xs with
  | nil =>
    have hn : (links.getD s.toNat default).next = s := UInt32.toNat_inj.mp (isList_nil.mp hl)
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    refine ⟨true, ?_, by simp [Sorted]⟩
    unfold list_is_sorted
    simp only [hn, sorted_eq, bind, Option.bind, pure]
    simp
  | cons x ys =>
    simp only [List.length_cons] at hlen hf
    obtain ⟨ok, i', st', e, hok⟩ := sorted_loop links keys s links.size.toUInt32 hb ys x
      (links.getD s.toNat default).next 0 fuel hl.chain.1 hl.chain.2 hl.close
      (by
        intro hm
        rcases List.mem_cons.mp hm with e | e
        · exact hl.fresh (by rw [e]; simp)
        · exact hl.fresh (List.mem_cons_of_mem _ e))
      (by rw [z0]; omega) (by omega)
    refine ⟨ok, ?_, hok⟩
    unfold list_is_sorted
    simp only [e, bind, Option.bind, pure]

end Oak.Stdlib.Intrusive.ListSort
