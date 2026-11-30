import Oak.Stdlib.IntrusiveListLaws

/-!
# Oak.Stdlib.IntrusiveListLoops — the loops of the extracted doubly linked list

Universal theorems about the loops of `stdlib/intrusive_list.oak` that
`IntrusiveListLaws.lean` leaves to tests, over the same abstraction
(`Ring`, `ListAt`).

## What is proved

- `list_size_spec`: on a ring structure, for a list with sentinel `s` that
  denotes `xs`, `list_size` returns the length of `xs` and leaves the hook
  array unchanged. Fuel: more than the length. The step bound of the loop
  (the size of the hook array) is never reached: a list has fewer elements
  than the array has hooks (`length_le_of_bounded`).

## What is not proved

`list_validate`, `list_reverse`, `list_splice_range`, `list_merge`,
`list_sort`, `list_is_sorted`.
-/

namespace Oak.Stdlib.Intrusive.ListLoops

open Oak.Stdlib.IntrusiveRing
open Oak.Stdlib.Intrusive

/-- Distinct indices below `n` are at most `n`. -/
theorem length_le_of_bounded : ∀ (n : Nat) (l : List Nat), l.Nodup →
    (∀ j ∈ l, j < n) → l.length ≤ n := by
  intro n
  induction n with
  | zero =>
    intro l _ hb
    cases l with
    | nil => simp
    | cons a l => exact absurd (hb a (by simp)) (by omega)
  | succ n ih =>
    intro l hn hb
    by_cases hex : n ∈ l
    · obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hex
      have hn' : (l1 ++ l2).Nodup := hn.sublist (by simp)
      have hle := ih (l1 ++ l2) hn' (fun j hj => by
        have hjl : j ∈ l1 ++ n :: l2 := by
          simp only [List.mem_append, List.mem_cons] at hj ⊢
          rcases hj with e | e
          · exact Or.inl e
          · exact Or.inr (Or.inr e)
        have hja : j ≠ n := by
          intro e
          subst e
          grind
        have h1 := hb j hjl
        omega)
      simp only [List.length_append, List.length_cons] at hle ⊢
      omega
    · have hle := ih l hn (fun j hj => by
        have h1 := hb j hj
        have h2 : j ≠ n := fun e => hex (by rw [← e]; exact hj)
        omega)
      omega

/-! ## `list_size` -/

/-- One iteration of the loop of `list_size`. -/
theorem size_eq (links : Array Link) (s bound count i : UInt32) (fuel : Nat) :
    list_size.loop1 links s bound count i (fuel + 1) =
      if i ≠ s ∧ count < bound then
        list_size.loop1 links s bound (count + 1) (links.getD i.toNat default).next fuel
      else some (count, i) := by
  rw [list_size.loop1]
  by_cases h1 : i = s
  · simp [h1]
  · by_cases h2 : count < bound <;> simp [h1, h2]

theorem size_loop (links : Array Link) (s bound : UInt32) (hb : bound.toNat = links.size) :
    ∀ (ys : List Nat) (a : Nat) (i count : UInt32) (fuel : Nat),
    Chain (nextOf links) a ys → nextOf links (lastOf a ys) = s.toNat →
    i.toNat = nextOf links a → s.toNat ∉ ys → count.toNat + ys.length < links.size →
    ys.length < fuel →
    ∃ cnt, list_size.loop1 links s bound count i fuel = some (cnt, s) ∧
      cnt.toNat = count.toNat + ys.length := by
  intro ys
  induction ys with
  | nil =>
    intro a i count fuel _ hclose hi _ _ hf
    have his : i = s := UInt32.toNat_inj.mp (by rw [hi]; exact hclose)
    obtain ⟨f, hfe⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    refine ⟨count, ?_, by simp⟩
    rw [hfe, size_eq, if_neg (fun hc => hc.1 his), his]
  | cons y ys ih =>
    intro a i count fuel hch hclose hi hs hc hf
    simp only [List.length_cons] at hc hf
    obtain ⟨f, hfe⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hiy : i.toNat = y := by rw [hi]; exact hch.1
    have hne : i ≠ s := fun e => hs (by rw [← hiy, e]; simp)
    have hbl := UInt32.toNat_lt bound
    have hlt : count < bound := UInt32.lt_iff_toNat_lt.mpr (by rw [hb]; omega)
    have hc1 : (count + 1).toNat = count.toNat + 1 := by
      have h1 : (1 : UInt32).toNat = 1 := rfl
      rw [UInt32.toNat_add, h1]
      exact Nat.mod_eq_of_lt (by omega)
    obtain ⟨cnt, e, hcnt⟩ := ih y (links.getD i.toNat default).next (count + 1) f hch.2
      (by simpa using hclose) (by rw [hiy]; rfl) (fun hm => hs (List.mem_cons_of_mem _ hm))
      (by rw [hc1]; omega) (by omega)
    refine ⟨cnt, ?_, by rw [hcnt, hc1]; simp only [List.length_cons]; omega⟩
    rw [hfe, size_eq, if_pos ⟨hne, hlt⟩]
    exact e

/-- **`list_size` returns the length of the sequence.** On a ring
structure, for the list with sentinel `s` denoting `xs`, with fuel above
the length; the hook array is unchanged. -/
theorem list_size_spec {links : Array Link} (h : Ring links) {s : UInt32} {xs : List Nat}
    (hs : s.toNat < links.size) (hl : ListAt links s.toNat xs) (fuel : Nat)
    (hf : xs.length < fuel) :
    ∃ cnt, list_size links s fuel = some (cnt, links) ∧ cnt.toNat = xs.length := by
  have hlen := length_le_of_bounded links.size (s.toNat :: xs) (IsList.nodup_cons hl)
    (IsList.lt h.wf hl hs)
  simp only [List.length_cons] at hlen
  have hb : links.size.toUInt32.toNat = links.size := by
    rw [Nat.toUInt32, UInt32.toNat_ofNat']
    exact Nat.mod_eq_of_lt h.size_lt
  have z0 : (0 : UInt32).toNat = 0 := rfl
  obtain ⟨cnt, e, hc⟩ := size_loop links s links.size.toUInt32 hb xs s.toNat
    (links.getD s.toNat default).next 0 fuel hl.chain hl.close rfl hl.fresh
    (by rw [z0]; omega) hf
  refine ⟨cnt, ?_, by rw [hc, z0]; omega⟩
  unfold list_size
  simp only [e, bind, Option.bind, pure]

end Oak.Stdlib.Intrusive.ListLoops
