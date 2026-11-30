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

- `list_validate_spec`: for every hook array whose size fits `u32`, every
  sentinel index and fuel above the array size plus one, `list_validate`
  returns, leaves the hook array unchanged, and answers `true` exactly
  when the list satisfies `ValidAt` for some sequence: the sentinel is in
  range, the `next` walk from it visits in-range hooks and returns, and
  `prev` undoes every `next` step of the walk. The sequence is then
  duplicate-free (`nodup_of_prev`). `ValidAt` speaks of one list only;
  `Ring` implies it for every list (`validAt_of_ring`,
  `list_validate_ring`), not the other way around.

- `list_reverse_spec`: for every hook array whose size fits `u32` and
  every list of it that satisfies `ValidAt` for `xs` (nothing is assumed
  about the other hooks), with fuel above the length plus one,
  `list_reverse` returns the array in which the two links of every hook of
  the list, the sentinel included, are exchanged and every other hook is
  untouched (`Reversed`); the list then satisfies `ValidAt` for
  `xs.reverse`. `list_reverse_refines` is the form on a ring structure:
  the result is a ring structure, the list denotes `xs.reverse`, and every
  list with another sentinel denotes what it did. `list_reverse_twice`:
  two calls restore the hook array.

## Elsewhere

`list_splice_range` is in `IntrusiveListRange.lean`, `list_merge` in
`IntrusiveListMerge.lean`, `list_is_sorted` in `IntrusiveListSort.lean`,
`list_sort` in `IntrusiveListSortLoops.lean`.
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

/-! ## `list_validate` -/

/-- The structural invariant of ONE list, the property `list_validate`
decides: the sentinel is in range, following `next` from it visits the
in-range hooks `xs` and returns, and `prev` undoes every `next` step of the
walk. It says nothing about hooks outside the list, so it is weaker than
`Ring` (which implies it: `validAt_of_ring`). -/
structure ValidAt (links : Array Link) (s : Nat) (xs : List Nat) : Prop where
  s_lt : s < links.size
  list : ListAt links s xs
  lt : ∀ x, x ∈ xs → x < links.size
  prev_next : ∀ x, x ∈ s :: xs → prevOf links (nextOf links x) = x

/-- Every list of a ring structure satisfies the invariant. -/
theorem validAt_of_ring {links : Array Link} (h : Ring links) {s : Nat} {xs : List Nat}
    (hs : s < links.size) (hl : ListAt links s xs) : ValidAt links s xs where
  s_lt := hs
  list := hl
  lt := fun x hx => ListAt.lt h hl hs x (List.mem_cons_of_mem _ hx)
  prev_next := fun x hx => h.wf.pn x (ListAt.lt h hl hs x hx)

/-- A member of a chain has a predecessor on the walk. -/
theorem chain_pred {N : Nat → Nat} : ∀ (zs : List Nat) (a x : Nat), Chain N a zs → x ∈ zs →
    ∃ w, w ∈ a :: zs ∧ N w = x := by
  intro zs
  induction zs with
  | nil => intro a x _ hx; cases hx
  | cons y zs ih =>
    intro a x hch hx
    rcases List.mem_cons.mp hx with e | hx
    · exact ⟨a, by simp, by rw [e]; exact hch.1⟩
    · obtain ⟨w, hw, e⟩ := ih y x hch.2 hx
      exact ⟨w, List.mem_cons_of_mem _ hw, e⟩

/-- A walk on which `P` undoes every `N` step, and which does not come back
to its start, repeats no hook: a first repeated hook would have two
predecessors. -/
theorem nodup_of_prev {N P : Nat → Nat} : ∀ (zs : List Nat) (a : Nat), Chain N a zs →
    (∀ x, x ∈ a :: zs → P (N x) = x) → a ∉ zs → zs.Nodup := by
  intro zs
  induction zs with
  | nil => intro _ _ _ _; exact List.nodup_nil
  | cons y zs ih =>
    intro a hch hp ha
    have hy : y ∉ zs := by
      intro hm
      obtain ⟨w, hw, e⟩ := chain_pred zs y y hch.2 hm
      have h1 := hp w (List.mem_cons_of_mem _ hw)
      have h2 := hp a (by simp)
      rw [e] at h1
      rw [hch.1, h1] at h2
      exact ha (h2 ▸ hw)
    exact List.nodup_cons.mpr ⟨hy, ih y hch.2 (fun x hx => hp x (List.mem_cons_of_mem _ hx)) hy⟩

/-- An iteration of the loop of `list_validate` that is not entered. -/
theorem validate_stop (links : Array Link) (s bound : UInt32) (ok done : Bool) (i steps : UInt32)
    (fuel : Nat) (h : ¬(ok = true ∧ done = false)) :
    list_validate.loop1 links s bound ok done i steps (fuel + 1) = some (ok, done, i, steps) := by
  rw [list_validate.loop1]
  cases ok <;> cases done <;> simp at h ⊢

/-- One iteration of the loop of `list_validate`. -/
theorem validate_eq (links : Array Link) (s bound : UInt32) (i steps : UInt32) (fuel : Nat) :
    list_validate.loop1 links s bound true false i steps (fuel + 1) =
      if (links.getD i.toNat default).next < bound ∧ steps < bound ∧
          (links.getD (links.getD i.toNat default).next.toNat default).prev = i then
        list_validate.loop1 links s bound true ((links.getD i.toNat default).next == s)
          (links.getD i.toNat default).next (steps + 1) fuel
      else list_validate.loop1 links s bound false false i steps fuel := by
  rw [list_validate.loop1]
  dsimp only
  generalize (links.getD i.toNat default).next = nx
  generalize (links.getD nx.toNat default).prev = pv
  by_cases h1 : nx < bound
  · have h1' : ¬(bound ≤ nx) := UInt32.not_le.mpr h1
    by_cases h2 : steps < bound
    · have h2' : ¬(bound ≤ steps) := UInt32.not_le.mpr h2
      by_cases h3 : pv = i <;> simp [h1, h2, h3, h1', h2']
    · have h2' : bound ≤ steps := UInt32.not_lt.mp h2
      simp [h2, h2']
  · have h1' : bound ≤ nx := UInt32.not_lt.mp h1
    simp [h1, h1']

/-- The loop never turns a failure into a success. -/
theorem validate_false (links : Array Link) (s bound : UInt32) (done : Bool) (i steps : UInt32)
    (fuel : Nat) (r : Bool × UInt32 × UInt32) :
    list_validate.loop1 links s bound false done i steps fuel ≠ some (true, r) := by
  cases fuel with
  | zero => simp [list_validate.loop1]
  | succ f =>
    rw [validate_stop _ _ _ _ _ _ _ _ (by simp)]
    simp

/-- The loop returns: every iteration that continues raises `steps`, and
`steps` cannot pass `bound`. -/
theorem validate_total (links : Array Link) (s bound : UInt32) :
    ∀ (fuel : Nat) (ok done : Bool) (i steps : UInt32), bound.toNat - steps.toNat + 2 ≤ fuel →
    ∃ r, list_validate.loop1 links s bound ok done i steps fuel = some r := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ h; omega
  | succ f ih =>
    intro ok done i steps hf
    by_cases hc : ok = true ∧ done = false
    · obtain ⟨rfl, rfl⟩ := hc
      rw [validate_eq]
      split
      · rename_i hc
        have hlt : steps.toNat < bound.toNat := UInt32.lt_iff_toNat_lt.mp hc.2.1
        have hbl := UInt32.toNat_lt bound
        have hs1 : (steps + 1).toNat = steps.toNat + 1 := by
          have h1 : (1 : UInt32).toNat = 1 := rfl
          rw [UInt32.toNat_add, h1]
          exact Nat.mod_eq_of_lt (by omega)
        exact ih _ _ _ _ (by rw [hs1]; omega)
      · obtain ⟨g, hg⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
        rw [hg, validate_stop _ _ _ _ _ _ _ _ (by simp)]
        exact ⟨_, rfl⟩
    · rw [validate_stop _ _ _ _ _ _ _ _ hc]
      exact ⟨_, rfl⟩

/-- Soundness of the loop: a run that accepts walked from `i` back to the
sentinel through hooks whose `next` is in range and undone by `prev`. -/
theorem validate_sound (links : Array Link) (s bound : UInt32) (hb : bound.toNat = links.size) :
    ∀ (fuel : Nat) (i steps : UInt32) (r : Bool × UInt32 × UInt32),
    list_validate.loop1 links s bound true false i steps fuel = some (true, r) →
    ∃ zs, Chain (nextOf links) i.toNat zs ∧ nextOf links (lastOf i.toNat zs) = s.toNat ∧
      s.toNat ∉ zs ∧
      ∀ x, x ∈ i.toNat :: zs → nextOf links x < links.size ∧ prevOf links (nextOf links x) = x := by
  intro fuel
  induction fuel with
  | zero => intro i steps r h; simp [list_validate.loop1] at h
  | succ f ih =>
    intro i steps r h
    rw [validate_eq] at h
    split at h
    · rename_i hc
      have hn : nextOf links i.toNat < links.size := by
        rw [← hb]
        exact UInt32.lt_iff_toNat_lt.mp hc.1
      have hp : prevOf links (nextOf links i.toNat) = i.toNat := congrArg UInt32.toNat hc.2.2
      by_cases hd : (links.getD i.toNat default).next = s
      · refine ⟨[], trivial, congrArg UInt32.toNat hd, by simp, ?_⟩
        intro x hx
        have : x = i.toNat := by simpa using hx
        subst this
        exact ⟨hn, hp⟩
      · have hbeq : ((links.getD i.toNat default).next == s) = false := by simpa using hd
        rw [hbeq] at h
        obtain ⟨zs, hch, hcl, hfr, hall⟩ := ih _ _ _ h
        refine ⟨nextOf links i.toNat :: zs, ⟨rfl, hch⟩, hcl, ?_, ?_⟩
        · intro hm
          rcases List.mem_cons.mp hm with e | e
          · exact hd (UInt32.toNat_inj.mp e.symm)
          · exact hfr e
        · intro x hx
          rcases List.mem_cons.mp hx with e | e
          · subst e
            exact ⟨hn, hp⟩
          · exact hall x e
    · exact absurd h (validate_false _ _ _ _ _ _ _ _)

/-- Completeness of the loop: on a walk back to the sentinel through hooks
whose `next` is in range and undone by `prev`, the loop accepts. -/
theorem validate_complete (links : Array Link) (s bound : UInt32) (hb : bound.toNat = links.size) :
    ∀ (ys : List Nat) (i steps : UInt32) (fuel : Nat),
    Chain (nextOf links) i.toNat ys → nextOf links (lastOf i.toNat ys) = s.toNat → s.toNat ∉ ys →
    (∀ x, x ∈ i.toNat :: ys → nextOf links x < links.size ∧ prevOf links (nextOf links x) = x) →
    steps.toNat + ys.length < links.size → ys.length + 1 < fuel →
    ∃ r, list_validate.loop1 links s bound true false i steps fuel = some (true, r) := by
  intro ys
  induction ys with
  | nil =>
    intro i steps fuel _ hcl _ hall hst hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 + 1 := ⟨fuel - 2, by simp at hf; omega⟩
    have hi := hall i.toNat (by simp)
    have hnext : (links.getD i.toNat default).next = s := UInt32.toNat_inj.mp hcl
    have hc : (links.getD i.toNat default).next < bound ∧ steps < bound ∧
        (links.getD (links.getD i.toNat default).next.toNat default).prev = i :=
      ⟨UInt32.lt_iff_toNat_lt.mpr (by rw [hb]; exact hi.1),
        UInt32.lt_iff_toNat_lt.mpr (by rw [hb]; simpa using hst), UInt32.toNat_inj.mp hi.2⟩
    rw [validate_eq, if_pos hc, hnext, validate_stop _ _ _ _ _ _ _ _ (by simp)]
    exact ⟨_, rfl⟩
  | cons y ys ih =>
    intro i steps fuel hch hcl hfr hall hst hf
    simp only [List.length_cons] at hst hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hi := hall i.toNat (by simp)
    have hy : (links.getD i.toNat default).next.toNat = y := hch.1
    have hne : (links.getD i.toNat default).next ≠ s := fun e => hfr (by rw [← hy, e]; simp)
    have hbeq : ((links.getD i.toNat default).next == s) = false := by simpa using hne
    have hc : (links.getD i.toNat default).next < bound ∧ steps < bound ∧
        (links.getD (links.getD i.toNat default).next.toNat default).prev = i :=
      ⟨UInt32.lt_iff_toNat_lt.mpr (by rw [hb]; exact hi.1),
        UInt32.lt_iff_toNat_lt.mpr (by rw [hb]; omega), UInt32.toNat_inj.mp hi.2⟩
    have hbl := UInt32.toNat_lt bound
    rw [hb] at hbl
    have hs1 : (steps + 1).toNat = steps.toNat + 1 := by
      have h1 : (1 : UInt32).toNat = 1 := rfl
      rw [UInt32.toNat_add, h1]
      exact Nat.mod_eq_of_lt (by omega)
    rw [validate_eq, if_pos hc, hbeq]
    refine ih _ _ f (by rw [hy]; exact hch.2) (by rw [hy]; simpa using hcl)
      (fun hm => hfr (List.mem_cons_of_mem _ hm))
      (fun x hx => hall x (List.mem_cons_of_mem _ (by rw [hy] at hx; exact hx)))
      (by rw [hs1]; omega) (by omega)

/-- **`list_validate` decides the invariant of the list.** For every hook
array whose size fits `u32`, every sentinel index and fuel above the array
size plus one: the call returns, leaves the hook array unchanged, and
answers `true` exactly when the list with sentinel `s` satisfies `ValidAt`
for some sequence. No precondition on the hook contents. -/
theorem list_validate_spec (links : Array Link) (hsz : links.size < 4294967296) (s : UInt32)
    (fuel : Nat) (hf : links.size + 2 ≤ fuel) :
    ∃ b, list_validate links s fuel = some (b, links) ∧
      (b = true ↔ ∃ xs, ValidAt links s.toNat xs) := by
  have hb : links.size.toUInt32.toNat = links.size := by
    rw [Nat.toUInt32, UInt32.toNat_ofNat']
    exact Nat.mod_eq_of_lt hsz
  have z0 : (0 : UInt32).toNat = 0 := rfl
  unfold list_validate
  by_cases hs : s.toNat < links.size
  · have hlt : ¬(links.size.toUInt32 ≤ s) := by
      rw [UInt32.not_le, UInt32.lt_iff_toNat_lt, hb]
      exact hs
    obtain ⟨⟨ok, r⟩, e⟩ := validate_total links s links.size.toUInt32 fuel true false s 0
      (by rw [hb, z0]; omega)
    refine ⟨ok, ?_, ?_⟩
    · simp [hlt, e]
    · constructor
      · intro hok
        subst hok
        obtain ⟨zs, hch, hcl, hfr, hall⟩ := validate_sound links s _ hb fuel s 0 r e
        have hnd := nodup_of_prev zs s.toNat hch (fun x hx => (hall x hx).2) hfr
        refine ⟨zs, hs, ⟨hch, hcl, hfr, hnd⟩, ?_, fun x hx => (hall x hx).2⟩
        intro x hx
        obtain ⟨w, hw, e⟩ := chain_pred zs s.toNat x hch hx
        rw [← e]
        exact (hall w hw).1
      · rintro ⟨xs, hv⟩
        have hlen := length_le_of_bounded links.size (s.toNat :: xs) (IsList.nodup_cons hv.list)
          (fun x hx => by
            rcases List.mem_cons.mp hx with e | e
            · exact e ▸ hs
            · exact hv.lt x e)
        simp only [List.length_cons] at hlen
        obtain ⟨r', e'⟩ := validate_complete links s _ hb xs s 0 fuel hv.list.chain hv.list.close
          hv.list.fresh (fun x hx => by
            refine ⟨?_, hv.prev_next x hx⟩
            rcases List.mem_cons.mp (IsList.next_mem hv.list hx) with e | e
            · rw [e]; exact hs
            · exact hv.lt _ e)
          (by rw [z0]; omega) (by omega)
        rw [e] at e'
        exact (Prod.mk.inj (Option.some.inj e')).1
  · have hge : links.size.toUInt32 ≤ s := by
      rw [UInt32.le_iff_toNat_le, hb]
      omega
    refine ⟨false, by simp [hge], ?_⟩
    constructor
    · intro h; cases h
    · rintro ⟨xs, hv⟩
      exact absurd hv.s_lt hs

/-- On a ring structure `list_validate` accepts every list. -/
theorem list_validate_ring {links : Array Link} (h : Ring links) {s : UInt32} {xs : List Nat}
    (hs : s.toNat < links.size) (hl : ListAt links s.toNat xs) (fuel : Nat)
    (hf : links.size + 2 ≤ fuel) : list_validate links s fuel = some (true, links) := by
  obtain ⟨b, e, hb⟩ := list_validate_spec links h.size_lt s fuel hf
  rw [e, hb.mpr ⟨xs, validAt_of_ring h hs hl⟩]

/-! ## `list_reverse` -/

/-- Reading a walk backwards: where `P` undoes every `N` step of the walk
`a, ys` that ends with a step to `b`, following `P` from `b` visits `ys` in
reverse and ends with a step to `a`. -/
theorem chain_reverse {N P : Nat → Nat} : ∀ (ys : List Nat) (a b : Nat), Chain N a ys →
    N (lastOf a ys) = b → (∀ x, x ∈ a :: ys → P (N x) = x) →
    Chain P b ys.reverse ∧ P (lastOf b ys.reverse) = a := by
  intro ys
  induction ys with
  | nil =>
    intro a b _ hcl hp
    have hcl' : N a = b := hcl
    have := hp a (by simp)
    rw [hcl'] at this
    exact ⟨trivial, this⟩
  | cons y ys ih =>
    intro a b hch hcl hp
    obtain ⟨h1, h2⟩ := ih y b hch.2 hcl (fun x hx => hp x (List.mem_cons_of_mem _ hx))
    have hpa : P y = a := by
      have := hp a (by simp)
      rw [hch.1] at this
      exact this
    rw [List.reverse_cons]
    refine ⟨(chain_append P b ys.reverse [y]).mpr ⟨h1, h2, trivial⟩, ?_⟩
    rw [lastOf_append]
    exact hpa

theorem nodup_reverse {l : List Nat} (h : l.Nodup) : l.reverse.Nodup :=
  List.pairwise_reverse.mpr (List.Pairwise.imp Ne.symm h)

/-- The `prev` links of a list spell its reverse. -/
theorem isList_reverse {N P : Nat → Nat} {s : Nat} {xs : List Nat} (h : IsList N s xs)
    (hp : ∀ x, x ∈ s :: xs → P (N x) = x) : IsList P s xs.reverse :=
  have hc := chain_reverse xs s s h.chain h.close hp
  ⟨hc.1, hc.2, by simpa using h.fresh, nodup_reverse h.nodup⟩

/-- Every hook of a list is the successor of a hook of the list. -/
theorem _root_.Oak.Stdlib.IntrusiveRing.IsList.pred {N : Nat → Nat} {s : Nat} {xs : List Nat} (h : IsList N s xs) {x : Nat}
    (hx : x ∈ s :: xs) : ∃ w, w ∈ s :: xs ∧ N w = x := by
  rcases List.mem_cons.mp hx with e | e
  · exact ⟨lastOf s xs, lastOf_mem_cons s xs, by rw [e]; exact h.close⟩
  · exact chain_pred xs s x h.chain e

/-- On a list whose `prev` undoes `next`, `prev` stays on the list and
`next` undoes it. -/
theorem _root_.Oak.Stdlib.IntrusiveRing.IsList.prev_mem {N P : Nat → Nat} {s : Nat} {xs : List Nat} (h : IsList N s xs)
    (hp : ∀ x, x ∈ s :: xs → P (N x) = x) {x : Nat} (hx : x ∈ s :: xs) :
    P x ∈ s :: xs ∧ N (P x) = x := by
  obtain ⟨w, hw, e⟩ := h.pred hx
  have := hp w hw
  rw [e] at this
  rw [this]
  exact ⟨hw, e⟩

/-- A list that shares a hook with a set closed under `N` has its sentinel
in the set. -/
theorem _root_.Oak.Stdlib.IntrusiveRing.IsList.sentinel_mem {N : Nat → Nat} {t : Nat} {ys : List Nat} (h : IsList N t ys)
    {R : List Nat} (hR : ∀ x, x ∈ R → N x ∈ R) {x : Nat} (hx : x ∈ t :: ys) (hxR : x ∈ R) :
    t ∈ R := by
  have key : ∀ (zs : List Nat) (a : Nat), Chain N a zs → a ∈ R → lastOf a zs ∈ R := by
    intro zs
    induction zs with
    | nil => intro a _ ha; exact ha
    | cons z zs ih =>
      intro a hch ha
      exact ih z hch.2 (hch.1 ▸ hR a ha)
  rcases List.mem_cons.mp hx with e | e
  · exact e ▸ hxR
  · obtain ⟨l1, l2, rfl⟩ := List.append_of_mem e
    have hch := ((chain_append N t l1 (x :: l2)).mp h.chain).2.2
    have hl := key l2 x hch hxR
    have hc := h.close
    rw [lastOf_append] at hc
    have := hR _ hl
    rw [show N (lastOf x l2) = t from hc] at this
    exact this

/-- Exchanging `N` and `P` on a set of hooks closed under both keeps the
ring structure. -/
theorem wf_reverse {n : Nat} {N P N' P' : Nat → Nat} (h : WF n N P) {R : List Nat}
    (hc : ∀ x, x ∈ R → x < n → N x ∈ R ∧ P x ∈ R)
    (hN : ∀ j, N' j = if j ∈ R then P j else N j)
    (hP : ∀ j, P' j = if j ∈ R then N j else P j) : WF n N' P' where
  nlt := fun j hj => by
    rw [hN]
    split
    · exact h.plt j hj
    · exact h.nlt j hj
  plt := fun j hj => by
    rw [hP]
    split
    · exact h.nlt j hj
    · exact h.plt j hj
  pn := fun j hj => by
    by_cases hm : j ∈ R
    · rw [hN, if_pos hm, hP, if_pos (hc j hm hj).2]
      exact h.np j hj
    · have hm' : N j ∉ R := by
        intro hx
        have := (hc _ hx (h.nlt j hj)).2
        rw [h.pn j hj] at this
        exact hm this
      rw [hN, if_neg hm, hP, if_neg hm']
      exact h.pn j hj
  np := fun j hj => by
    by_cases hm : j ∈ R
    · rw [hP, if_pos hm, hN, if_pos (hc j hm hj).1]
      exact h.pn j hj
    · have hm' : P j ∉ R := by
        intro hx
        have := (hc _ hx (h.plt j hj)).1
        rw [h.np j hj] at this
        exact hm this
      rw [hP, if_neg hm, hN, if_neg hm']
      exact h.np j hj

/-- A hook with its two links exchanged. -/
def flip (l : Link) : Link := { next := l.prev, prev := l.next }

/-- `out` is `links` with the two links of every hook of the list with
sentinel `s` and sequence `xs` exchanged, the sentinel included, and every
other hook untouched: what `list_reverse` computes (`list_reverse_spec`). -/
structure Reversed (links out : Array Link) (s : Nat) (xs : List Nat) : Prop where
  size : out.size = links.size
  hooks : ∀ j, out.getD j default =
    if j ∈ s :: xs then flip (links.getD j default) else links.getD j default

theorem Reversed.next {links out : Array Link} {s : Nat} {xs : List Nat}
    (h : Reversed links out s xs) (j : Nat) :
    nextOf out j = if j ∈ s :: xs then prevOf links j else nextOf links j := by
  unfold nextOf prevOf
  rw [h.hooks]
  split <;> rfl

theorem Reversed.prev {links out : Array Link} {s : Nat} {xs : List Nat}
    (h : Reversed links out s xs) (j : Nat) :
    prevOf out j = if j ∈ s :: xs then nextOf links j else prevOf links j := by
  unfold nextOf prevOf
  rw [h.hooks]
  split <;> rfl

/-- The reversed list denotes the reversed sequence and satisfies the
invariant of one list. -/
theorem Reversed.valid {links out : Array Link} {s : Nat} {xs : List Nat}
    (h : Reversed links out s xs) (hv : ValidAt links s xs) : ValidAt out s xs.reverse where
  s_lt := by rw [h.size]; exact hv.s_lt
  list := by
    refine isList_frame (fun x hx => ?_) (isList_reverse hv.list hv.prev_next)
    rw [h.next, if_pos (by simpa using hx)]
  lt := fun x hx => by rw [h.size]; exact hv.lt x (by simpa using hx)
  prev_next := fun x hx => by
    have hx' : x ∈ s :: xs := by simpa using hx
    have hm := hv.list.prev_mem hv.prev_next hx'
    rw [h.next, if_pos hx', h.prev, if_pos hm.1]
    exact hm.2

/-- Reversal keeps the ring structure of the whole hook array. -/
theorem Reversed.ring {links out : Array Link} {s : Nat} {xs : List Nat}
    (h : Reversed links out s xs) (hr : Ring links) (hl : ListAt links s xs)
    (hs : s < links.size) : Ring out where
  size_lt := by rw [h.size]; exact hr.size_lt
  wf := by
    rw [h.size]
    have hp : ∀ x, x ∈ s :: xs → prevOf links (nextOf links x) = x :=
      fun x hx => hr.wf.pn x (ListAt.lt hr hl hs x hx)
    exact wf_reverse hr.wf (fun x hx _ => ⟨hl.next_mem hx, (hl.prev_mem hp hx).1⟩) h.next h.prev

/-- The frame of reversal: a list with another sentinel denotes what it
did. -/
theorem Reversed.frame {links out : Array Link} {s : Nat} {xs : List Nat}
    (h : Reversed links out s xs) (hl : ListAt links s xs) {t : Nat} {ys : List Nat}
    (ht : ListAt links t ys) (hne : t ∉ s :: xs) : ListAt out t ys := by
  refine isList_frame (fun x hx => ?_) ht
  have hx' : x ∉ s :: xs := fun hm => hne (ht.sentinel_mem (fun y hy => hl.next_mem hy) hx hm)
  rw [h.next, if_neg hx']

/-- An iteration of the loop of `list_reverse`. -/
theorem reverse_eq (links : Array Link) (s bound i steps : UInt32) (fuel : Nat)
    (h : steps < bound) :
    list_reverse.loop1 links s bound i steps (fuel + 1) =
      list_reverse.loop1 (links.setIfInBounds i.toNat (flip (links.getD i.toNat default))) s bound
        (links.getD i.toNat default).next
        (if (links.getD i.toNat default).next = s then bound else steps + 1) fuel := by
  rw [list_reverse.loop1]
  dsimp only
  generalize links.getD i.toNat default = node
  simp [h, flip]

theorem reverse_stop (links : Array Link) (s bound i steps : UInt32) (fuel : Nat)
    (h : ¬steps < bound) :
    list_reverse.loop1 links s bound i steps (fuel + 1) = some (links, i, steps) := by
  rw [list_reverse.loop1]
  simp [h]

/-- The loop of `list_reverse` from hook `i` with the walk `ys` back to the
sentinel still ahead: it exchanges the links of `i` and of every hook of
`ys` and of no other hook. -/
theorem reverse_loop (s bound : UInt32) :
    ∀ (ys : List Nat) (cur : Array Link) (i steps : UInt32) (fuel : Nat),
    bound.toNat = cur.size →
    Chain (nextOf cur) i.toNat ys → nextOf cur (lastOf i.toNat ys) = s.toNat → s.toNat ∉ ys →
    (i.toNat :: ys).Nodup → (∀ x, x ∈ i.toNat :: ys → x < cur.size) →
    steps.toNat + ys.length < cur.size → ys.length + 1 < fuel →
    ∃ out r, list_reverse.loop1 cur s bound i steps fuel = some (out, r) ∧ out.size = cur.size ∧
      ∀ j, out.getD j default =
        if j ∈ i.toNat :: ys then flip (cur.getD j default) else cur.getD j default := by
  intro ys
  induction ys with
  | nil =>
    intro cur i steps fuel hb _ hcl _ _ hall hst hf
    have hi := hall i.toNat (by simp)
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 + 1 := ⟨fuel - 2, by simp at hf; omega⟩
    have hlt : steps < bound := UInt32.lt_iff_toNat_lt.mpr (by rw [hb]; simpa using hst)
    have hnext : (cur.getD i.toNat default).next = s := UInt32.toNat_inj.mp hcl
    rw [reverse_eq _ _ _ _ _ _ hlt, if_pos hnext, reverse_stop _ _ _ _ _ _ (UInt32.lt_irrefl _)]
    refine ⟨_, _, rfl, by simp, fun j => ?_⟩
    rw [getD_set]
    by_cases hj : j = i.toNat
    · subst hj
      simp [hi]
    · have hj' : ¬(i.toNat = j) := fun e => hj e.symm
      simp [hj, hj']
  | cons y ys ih =>
    intro cur i steps fuel hb hch hcl hfr hnd hall hst hf
    have hi := hall i.toNat (by simp)
    simp only [List.length_cons] at hst hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hlt : steps < bound := UInt32.lt_iff_toNat_lt.mpr (by rw [hb]; omega)
    have hy : (cur.getD i.toNat default).next.toNat = y := hch.1
    have hne : (cur.getD i.toNat default).next ≠ s := fun e => hfr (by rw [← hy, e]; simp)
    have hbl := UInt32.toNat_lt bound
    rw [hb] at hbl
    have hs1 : (steps + 1).toNat = steps.toNat + 1 := by
      have h1 : (1 : UInt32).toNat = 1 := rfl
      rw [UInt32.toNat_add, h1]
      exact Nat.mod_eq_of_lt (by omega)
    have hnd' := List.nodup_cons.mp hnd
    -- The stores so far touch no hook still ahead.
    have hkeep : ∀ x, x ∈ y :: ys →
        nextOf (cur.setIfInBounds i.toNat (flip (cur.getD i.toNat default))) x = nextOf cur x := by
      intro x hx
      rw [nextOf_set, if_neg]
      intro hc
      exact hnd'.1 (hc.1 ▸ hx)
    obtain ⟨out, r, e, hsz, hout⟩ := ih (cur.setIfInBounds i.toNat (flip (cur.getD i.toNat default)))
      (cur.getD i.toNat default).next (steps + 1) f (by simpa using hb)
      (by rw [hy]; exact chain_congr_all hkeep hch.2)
      (by rw [hy, hkeep _ (lastOf_mem_cons y ys)]; simpa using hcl)
      (fun hm => hfr (List.mem_cons_of_mem _ hm)) (by rw [hy]; exact hnd'.2)
      (fun x hx => by
        rw [Array.size_setIfInBounds]
        exact hall x (List.mem_cons_of_mem _ (by rw [hy] at hx; exact hx)))
      (by rw [hs1, Array.size_setIfInBounds]; omega) (by omega)
    rw [reverse_eq _ _ _ _ _ _ hlt, if_neg hne]
    refine ⟨out, r, e, by rw [hsz]; simp, fun j => ?_⟩
    rw [hout, hy, getD_set]
    by_cases hj : j = i.toNat
    · subst hj
      simp [hi, hnd'.1]
    · have hj' : ¬(i.toNat = j) := fun e => hj e.symm
      simp [hj, hj']

/-- **`list_reverse` reverses the list.** For every hook array whose size
fits `u32` and every list of it that satisfies the invariant of one list
(`ValidAt`; no assumption on the other hooks), with fuel above the length
plus one: the call returns the array in which the two links of every hook
of the list are exchanged and no other hook is touched (`Reversed`), and
the list then denotes the reversed sequence and satisfies the invariant. -/
theorem list_reverse_spec {links : Array Link} (hsz : links.size < 4294967296) {s : UInt32}
    {xs : List Nat} (hv : ValidAt links s.toNat xs) (fuel : Nat) (hf : xs.length + 1 < fuel) :
    ∃ out, list_reverse links s fuel = some ((), out) ∧ Reversed links out s.toNat xs ∧
      ValidAt out s.toNat xs.reverse := by
  have hall : ∀ x, x ∈ s.toNat :: xs → x < links.size := by
    intro x hx
    rcases List.mem_cons.mp hx with e | e
    · exact e ▸ hv.s_lt
    · exact hv.lt x e
  have hlen := length_le_of_bounded links.size (s.toNat :: xs) (IsList.nodup_cons hv.list) hall
  simp only [List.length_cons] at hlen
  have hb : links.size.toUInt32.toNat = links.size := by
    rw [Nat.toUInt32, UInt32.toNat_ofNat']
    exact Nat.mod_eq_of_lt hsz
  have z0 : (0 : UInt32).toNat = 0 := rfl
  obtain ⟨out, r, e, hsize, hout⟩ := reverse_loop s links.size.toUInt32 xs links s 0 fuel hb
    hv.list.chain hv.list.close hv.list.fresh (IsList.nodup_cons hv.list) hall
    (by rw [z0]; omega) hf
  have hrev : Reversed links out s.toNat xs := ⟨hsize, hout⟩
  refine ⟨out, ?_, hrev, hrev.valid hv⟩
  unfold list_reverse
  simp only [e, bind, Option.bind, pure]

/-- **`list_reverse` on a ring structure.** The list with sentinel `s`
denoting `xs` denotes `xs.reverse` afterwards; the hook array is still a
ring structure; hooks outside the list are untouched, so every list with
another sentinel denotes what it did. -/
theorem list_reverse_refines {links : Array Link} (h : Ring links) {s : UInt32} {xs : List Nat}
    (hs : s.toNat < links.size) (hl : ListAt links s.toNat xs) (fuel : Nat)
    (hf : xs.length + 1 < fuel) :
    ∃ out, list_reverse links s fuel = some ((), out) ∧ Ring out ∧
      ListAt out s.toNat xs.reverse ∧
      (∀ j, j ∉ s.toNat :: xs → out.getD j default = links.getD j default) ∧
      (∀ t ys, ListAt links t ys → t ∉ s.toNat :: xs → ListAt out t ys) := by
  obtain ⟨out, e, hrev, hv⟩ := list_reverse_spec h.size_lt (validAt_of_ring h hs hl) fuel hf
  refine ⟨out, e, hrev.ring h hl hs, hv.list, fun j hj => ?_, fun t ys ht hne => hrev.frame hl ht hne⟩
  rw [hrev.hooks, if_neg hj]

/-- Reversing twice restores every hook. -/
theorem list_reverse_twice {links : Array Link} (hsz : links.size < 4294967296) {s : UInt32}
    {xs : List Nat} (hv : ValidAt links s.toNat xs) (fuel : Nat) (hf : xs.length + 1 < fuel) :
    ∃ mid, list_reverse links s fuel = some ((), mid) ∧
      list_reverse mid s fuel = some ((), links) := by
  obtain ⟨mid, e, hrev, hv'⟩ := list_reverse_spec hsz hv fuel hf
  obtain ⟨out, e', hrev', _⟩ := list_reverse_spec (by rw [hrev.size]; exact hsz) hv' fuel
    (by simpa using hf)
  refine ⟨mid, e, ?_⟩
  rw [e']
  have : out = links := by
    apply Array.ext
    · rw [hrev'.size, hrev.size]
    · intro j h1 h2
      have hj := hrev'.hooks j
      rw [hrev.hooks] at hj
      have e1 : out.getD j default = out[j] := by simp [Array.getD, h1]
      have e2 : links.getD j default = links[j] := by simp [Array.getD, h2]
      rw [← e1, ← e2, hj]
      by_cases hm : j ∈ s.toNat :: xs
      · have hm' : j ∈ s.toNat :: xs.reverse := by simpa using hm
        simp [hm, hm', flip]
      · have hm' : j ∉ s.toNat :: xs.reverse := by simpa using hm
        simp [hm, hm']
  rw [this]

end Oak.Stdlib.Intrusive.ListLoops
