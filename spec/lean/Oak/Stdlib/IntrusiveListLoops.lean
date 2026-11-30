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

## What is not proved

`list_reverse`, `list_splice_range`, `list_merge`, `list_sort`,
`list_is_sorted`.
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

end Oak.Stdlib.Intrusive.ListLoops
