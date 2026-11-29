import Oak.SATPropagationExtracted

/-! Correctness of the innermost watch-replacement loop of the production solver.
The extracted UInt32 cursor and remaining count determine the first eligible
literal, the six possible write locations, and the state returned to propagation.
Memory operations use the extraction’s array semantics. The circular coverage
result assumes the initial cursor lies in the unwatched suffix of the clause. -/

namespace Oak.SATPropagation.WatchSearch

def advance (n j : UInt32) : UInt32 := if j + 1 == n then 2 else j + 1

/-- Entries in search order, paired with the number of slots left after each visit. -/
def visits (n j : UInt32) : Nat → List (UInt32 × Nat)
  | 0 => []
  | r + 1 => (j, r) :: visits n (advance n j) r

def finish (n j : UInt32) : Nat → UInt32
  | 0 => j
  | r + 1 => finish n (advance n j) r

def literal (l : SatLayout) (mem : Array UInt32) (start j : UInt32) : UInt32 :=
  mem.getD (l.store_at + start + j).toNat 0

def available (l : SatLayout) (mem : Array UInt32) (start j : UInt32) : Bool :=
  let lit := literal l mem start j
  let value := mem.getD (l.assign_at + (lit >>> (1 : UInt32))).toNat 0
  value == 0 || value == 1 + (lit &&& 1)

/-- Swap the selected literal into the watched slot and move the watch-list node. -/
def relocate (l : SatLayout) (mem : Array UInt32) (falsified prev node next k start j : UInt32) :
    Array UInt32 :=
  let lit := literal l mem start j
  let a := mem.setIfInBounds (l.store_at + start + j).toNat falsified
  let a := a.setIfInBounds (l.store_at + start + k).toNat lit
  let a := a.setIfInBounds (l.watch_block_at + (node ^^^ 1)).toNat lit
  let a := if prev == SAT_NONE then a.setIfInBounds (l.watch_head_at + falsified).toNat next
           else a.setIfInBounds (l.watch_next_at + prev).toNat next
  let head := (l.watch_head_at + lit).toNat
  let a := a.setIfInBounds (l.watch_next_at + node).toNat (a.getD head 0)
  a.setIfInBounds head node

private theorem stopped (l : SatLayout) (a : Array UInt32) (f p node next k start n r j : UInt32)
    (fuel : Nat) :
    sat_propagate.loop3 l a f p node next true k start n r j (fuel + 1) = some (a, true, r, j) := by
  simp [sat_propagate.loop3]

private theorem step (l : SatLayout) (a : Array UInt32) (f p node next k start n r j : UInt32)
    (fuel : Nat) (positive : 0 < r) :
    sat_propagate.loop3 l a f p node next false k start n r j (fuel + 1) =
      if available l a start j then
        sat_propagate.loop3 l (relocate l a f p node next k start j) f p node next true k start n
          (r - 1) (advance n j) fuel
      else sat_propagate.loop3 l a f p node next false k start n (r - 1) (advance n j) fuel := by
  unfold available relocate literal advance
  simp only [sat_propagate.loop3, positive, decide_true, Bool.not_false, Bool.and_self,
    if_true, sat_lit_true, Option.pure_def]
  split
  all_goals split <;> simp_all
  all_goals split <;> simp_all

/-- With enough fuel the production loop relocates exactly the first eligible watch,
or leaves the arena unchanged when the entire search fails. The result includes
the remaining count and cursor published by propagation. -/
theorem first_available (l : SatLayout) (mem : Array UInt32) (f prev node next k start n j r : UInt32)
    (fuel : Nat) (enough : r.toNat < fuel) :
    sat_propagate.loop3 l mem f prev node next false k start n r j fuel =
      some (match (visits n j r.toNat).find? (fun entry => available l mem start entry.1) with
      | some (slot, left) => (relocate l mem f prev node next k start slot, true,
                              UInt32.ofNat left, advance n slot)
      | none => (mem, false, 0, finish n j r.toNat)) := by
  generalize h : r.toNat = count at *
  induction count generalizing r j fuel with
  | zero =>
    have hz : r = 0 := UInt32.toNat_inj.mp h
    subst r
    cases fuel with
    | zero => omega
    | succ fuel => simp [sat_propagate.loop3, visits, finish]
  | succ count ih =>
    have hr : 0 < r := UInt32.lt_iff_toNat_lt.mpr (by simp; omega)
    have one : (1 : UInt32) ≤ r := UInt32.le_iff_toNat_le.mpr (by simp; omega)
    have pred : (r - 1).toNat = count := by
      rw [UInt32.toNat_sub_of_le _ _ one]
      simp
      omega
    have word : r - 1 = UInt32.ofNat count := by simp [← pred]
    cases fuel with
    | zero => omega
    | succ fuel =>
      have hmore : count < fuel := by omega
      rw [step (positive := hr)]
      cases pick : available l mem start j with
      | false =>
        simpa [pick, visits, finish, List.find?_cons] using ih (advance n j) (r - 1) fuel pred hmore
      | true =>
        obtain ⟨z, rfl⟩ : ∃ z, fuel = z + 1 := by cases fuel <;> simp_all
        simp [pick, visits, stopped, word]

/-- Inverting a move identifies the first eligible slot, the exact six-write
relocation and the next cursor. A successful early exit needs fuel only up
to the selected slot. -/
theorem moved_result {l m f prev node next k start n r j fuel out left cursor}
    (ran : sat_propagate.loop3 l m f prev node next false k start n r j fuel =
      some (out, true, left, cursor)) :
    ∃ slot t, (visits n j r.toNat).find? (fun e => available l m start e.1) = some (slot, t) ∧
      out = relocate l m f prev node next k start slot ∧ left = UInt32.ofNat t ∧ cursor = advance n slot := by
  induction fuel generalizing r j with
  | zero => simp [sat_propagate.loop3] at ran
  | succ fuel ih =>
    by_cases zero : r = 0
    · simp [zero, sat_propagate.loop3] at ran
    · have nz : r.toNat ≠ 0 := fun h => zero (UInt32.toNat_inj.mp h)
      have positive : 0 < r := UInt32.lt_iff_toNat_lt.mpr (by change 0 < r.toNat; omega)
      have one : (1 : UInt32) ≤ r := UInt32.le_iff_toNat_le.mpr (UInt32.lt_iff_toNat_lt.mp positive)
      have pred : (r - 1).toNat + 1 = r.toNat := by rw [UInt32.toNat_sub_of_le _ _ one]; simp; omega
      rw [step _ _ _ _ _ _ _ _ _ _ _ _ positive] at ran
      cases pick : available l m start j with
      | false =>
        simp only [pick, Bool.false_eq_true, if_false] at ran
        obtain ⟨slot, t, first, other⟩ := ih ran
        exact ⟨slot, t, by rw [← pred]; simpa [visits, List.find?_cons, pick] using first, other⟩
      | true =>
        simp only [pick, if_true] at ran
        cases fuel with
        | zero => simp [sat_propagate.loop3] at ran
        | succ fuel =>
          rw [stopped] at ran
          obtain ⟨hout, hleft, hcursor⟩ := (show _ = out ∧ r - 1 = left ∧ advance n j = cursor by simpa using ran)
          exact ⟨j, (r-1).toNat, by rw [← pred]; simp [visits, pick], hout.symm, by simp [← hleft], hcursor.symm⟩

/-- An observed nonmoving return cannot come from a truncated scan. It has
examined all remaining slots, rejected every candidate, and performed no
arena writes. The output arena, count and cursor are unconstrained on entry
to this implication. -/
theorem unmoved {l m f prev node next k start n r j fuel out left cursor}
    (ran : sat_propagate.loop3 l m f prev node next false k start n r j fuel =
      some (out, false, left, cursor)) :
    r.toNat < fuel ∧ out = m ∧ left = 0 ∧ cursor = finish n j r.toNat ∧
      (visits n j r.toNat).find? (fun e => available l m start e.1) = none := by
  have enough : r.toNat < fuel := by
    induction fuel generalizing r j with
    | zero => simp [sat_propagate.loop3] at ran
    | succ fuel ih =>
      by_cases zero : r = 0
      · simp [zero]
      · have positive : 0 < r := UInt32.lt_iff_toNat_lt.mpr (by
          have : r.toNat ≠ 0 := fun eq => zero (UInt32.toNat_inj.mp eq)
          change 0 < r.toNat; omega)
        rw [step _ _ _ _ _ _ _ _ _ _ _ _ positive] at ran
        split at ran
        · cases fuel with
          | zero => simp [sat_propagate.loop3] at ran
          | succ fuel => simp [stopped] at ran
        · have smaller := ih ran
          have one : (1 : UInt32) ≤ r := UInt32.le_iff_toNat_le.mpr (UInt32.lt_iff_toNat_lt.mp positive)
          rw [UInt32.toNat_sub_of_le _ _ one] at smaller
          change r.toNat - 1 < fuel at smaller
          omega
  rw [first_available _ _ _ _ _ _ _ _ _ _ _ _ enough] at ran
  cases pick : (visits n j r.toNat).find? (fun e => available l m start e.1) with
  | none => simp_all
  | some pair => obtain ⟨i,t⟩ := pair; simp [pick] at ran

private def distance (n j slot : UInt32) : Nat :=
  if j ≤ slot then slot.toNat - j.toNat else n.toNat - j.toNat + (slot.toNat - 2)

private theorem advance_nat (n j : UInt32) (hj : j < n) :
    (advance n j).toNat = if j.toNat + 1 = n.toNat then 2 else j.toNat + 1 := by
  have bound := n.toNat_lt
  have lt := UInt32.lt_iff_toNat_lt.mp hj
  have inc : (j + 1).toNat = j.toNat + 1 := by
    rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by simp only [UInt32.toNat_one]; omega)]
    rfl
  by_cases e : j + 1 = n
  · have hn : j.toNat + 1 = n.toNat := inc ▸ congrArg UInt32.toNat e
    simp [advance, e, hn]
  · have hn : j.toNat + 1 ≠ n.toNat := fun h => e (UInt32.toNat_inj.mp (inc.trans h))
    simp [advance, e, hn, inc]

private theorem next_inside (n j : UInt32) (lo : 2 ≤ j) (hi : j < n) :
    2 ≤ advance n j ∧ advance n j < n := by
  rw [UInt32.le_iff_toNat_le, UInt32.lt_iff_toNat_lt, advance_nat n j hi]
  rw [UInt32.le_iff_toNat_le] at lo
  rw [UInt32.lt_iff_toNat_lt] at hi
  simp at *
  split <;> omega

private theorem distance_step (n j slot : UInt32) (lo : 2 ≤ j) (hi : j < n)
    (slo : 2 ≤ slot) (shi : slot < n) (ne : j ≠ slot) :
    distance n (advance n j) slot + 1 = distance n j slot := by
  have neq : j.toNat ≠ slot.toNat := fun h => ne (UInt32.toNat_inj.mp h)
  simp only [distance, UInt32.le_iff_toNat_le, advance_nat n j hi]
  rw [UInt32.le_iff_toNat_le] at lo slo
  rw [UInt32.lt_iff_toNat_lt] at hi shi
  simp at lo slo
  by_cases wrap : j.toNat + 1 = n.toNat <;> simp only [wrap, if_true, if_false]
  all_goals split <;> split <;> omega

private theorem reach (n slot : UInt32) (slo : 2 ≤ slot) (shi : slot < n) (len : Nat) (j : UInt32)
    (lo : 2 ≤ j) (hi : j < n) (room : distance n j slot < len) :
    ∃ left, (slot, left) ∈ visits n j len := by
  induction len generalizing j with
  | zero => omega
  | succ len ih =>
    by_cases e : j = slot
    · exact ⟨len, by simp [visits, e]⟩
    · obtain ⟨nl, nh⟩ := next_inside n j lo hi
      have ds := distance_step n j slot lo hi slo shi e
      obtain ⟨left, hl⟩ := ih (advance n j) nl nh (by omega)
      exact ⟨left, List.mem_cons_of_mem _ hl⟩

theorem visits_inside (n j slot : UInt32) (lo : 2 ≤ j) (hi : j < n) (len left : Nat)
    (found : (slot, left) ∈ visits n j len) : 2 ≤ slot ∧ slot < n := by
  induction len generalizing j with
  | zero => simp [visits] at found
  | succ len ih =>
    simp only [visits, List.mem_cons, Prod.mk.injEq] at found
    rcases found with ⟨rfl, _⟩ | later
    · exact ⟨lo, hi⟩
    · obtain ⟨nl, nh⟩ := next_inside n j lo hi
      exact ih (advance n j) nl nh later

/-- A full circuit visits every unwatched slot, including those preceding the cursor. -/
theorem visits_suffix (n j slot : UInt32) (lo : 2 ≤ j) (hi : j < n) :
    (∃ left, (slot, left) ∈ visits n j (n.toNat - 2)) ↔ 2 ≤ slot ∧ slot < n := by
  constructor
  · rintro ⟨left, h⟩
    exact visits_inside n j slot lo hi _ left h
  · rintro ⟨slo, shi⟩
    apply reach n slot slo shi _ j lo hi
    simp only [distance, UInt32.le_iff_toNat_le]
    rw [UInt32.le_iff_toNat_le] at lo slo
    rw [UInt32.lt_iff_toNat_lt] at hi shi
    simp at lo slo
    split <;> omega

private theorem reached_distance (n j slot : UInt32) (lo : 2 ≤ j) (hi : j < n)
    (len left : Nat) (found : (slot, left) ∈ visits n j len) : distance n j slot < len := by
  induction len generalizing j with
  | zero => simp [visits] at found
  | succ len ih =>
    by_cases e : j = slot
    · subst slot
      simp [distance]
    · obtain ⟨slo, shi⟩ := visits_inside n j slot lo hi (len + 1) left found
      obtain ⟨nl, nh⟩ := next_inside n j lo hi
      have ds := distance_step n j slot lo hi slo shi e
      have later : (slot, left) ∈ visits n (advance n j) len := by
        simpa [visits, Ne.symm e] using found
      have within := ih (advance n j) nl nh later
      omega

/-- Within a single circuit the loop examines each slot at most once. -/
theorem visits_nodup (n j : UInt32) (lo : 2 ≤ j) (hi : j < n) (len : Nat)
    (bounded : len ≤ n.toNat - 2) : ((visits n j len).map Prod.fst).Nodup := by
  induction len generalizing j with
  | zero => simp [visits]
  | succ len ih =>
    obtain ⟨nl, nh⟩ := next_inside n j lo hi
    simp only [visits, List.map_cons, List.nodup_cons]
    refine ⟨?_, ih (advance n j) nl nh (by omega)⟩
    intro later
    obtain ⟨⟨slot, left⟩, pos, eq⟩ := List.mem_map.mp later
    change slot = j at eq
    subst slot
    have back := reached_distance n (advance n j) j nl nh len left pos
    have turn := advance_nat n j hi
    rw [UInt32.le_iff_toNat_le] at lo
    rw [UInt32.lt_iff_toNat_lt] at hi
    simp at lo
    simp only [distance, UInt32.le_iff_toNat_le, turn] at back
    by_cases wrap : j.toNat + 1 = n.toNat <;> simp only [wrap, if_true, if_false] at back
    all_goals split at back <;> omega

/-- Across a whole suffix, a failed search is equivalent to every candidate being false. -/
theorem no_watch_iff (l : SatLayout) (mem : Array UInt32) (start n j : UInt32)
    (lo : 2 ≤ j) (hi : j < n) :
    (visits n j (n.toNat - 2)).find? (fun entry => available l mem start entry.1) = none ↔
      ∀ slot, 2 ≤ slot → slot < n → available l mem start slot = false := by
  rw [List.find?_eq_none]
  constructor
  · intro rejected slot hlo hhi
    obtain ⟨left, pos⟩ := (visits_suffix n j slot lo hi).mpr ⟨hlo, hhi⟩
    simpa using rejected (slot, left) pos
  · rintro rejected ⟨slot, left⟩ pos
    obtain ⟨hlo, hhi⟩ := (visits_suffix n j slot lo hi).mp ⟨left, pos⟩
    simpa using rejected slot hlo hhi

/-- The extracted loop can exhaust a complete circuit without changing the arena
exactly when every unwatched literal is ineligible for replacement. -/
theorem exhausts_iff (l : SatLayout) (mem : Array UInt32) (f prev node next k start n j : UInt32)
    (fuel : Nat) (lo : 2 ≤ j) (hi : j < n) (enough : n.toNat - 2 < fuel) :
    sat_propagate.loop3 l mem f prev node next false k start n (n - 2) j fuel =
        some (mem, false, 0, finish n j (n.toNat - 2)) ↔
      ∀ slot, 2 ≤ slot → slot < n → available l mem start slot = false := by
  have len : (n - 2).toNat = n.toNat - 2 := by
    rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_trans lo (UInt32.le_of_lt hi))]
    rfl
  rw [first_available _ _ _ _ _ _ _ _ _ _ _ _ (len ▸ enough), len,
      ← no_watch_iff l mem start n j lo hi]
  cases (visits n j (n.toNat - 2)).find? (fun entry => available l mem start entry.1) with
  | none => simp
  | some entry =>
    obtain ⟨slot, left⟩ := entry
    simp

/-- With two watched slots and no suffix, propagation performs no search or write. -/
theorem binary_clause (l : SatLayout) (a : Array UInt32) (f p node next k start j : UInt32)
    (fuel : Nat) :
    sat_propagate.loop3 l a f p node next false k start 2 0 j (fuel + 1) =
      some (a, false, 0, j) := by
  simp [sat_propagate.loop3]

/-- For a valid three-literal clause the circular cursor is necessarily the
only suffix slot. One eligibility test determines the heap and the next cursor. -/
theorem ternary_clause (l : SatLayout) (a : Array UInt32)
    (f p node next k start j : UInt32) (fuel : Nat) (lo : 2 ≤ j) (hi : j < 3) :
    sat_propagate.loop3 l a f p node next false k start 3 1 j (fuel + 2) =
      some (if available l a start 2 then (relocate l a f p node next k start 2, true, 0, 2)
            else (a, false, 0, 2)) := by
  have hj : j = 2 := UInt32.toNat_inj.mp (by
    rw [UInt32.le_iff_toNat_le] at lo
    rw [UInt32.lt_iff_toNat_lt] at hi
    simp at lo hi ⊢
    omega)
  subst j
  rw [first_available _ _ _ _ _ _ _ _ _ _ _ _ (by simp)]
  cases h : available l a start 2 <;> simp [visits, finish, advance, h]

/-- The two clause positions, opposite blocker, incoming link and the two links
at the destination literal are the only words affected by a successful move. -/
def writeSlots (l : SatLayout) (mem : Array UInt32) (falsified prev node k start j : UInt32) : List Nat :=
  [(l.store_at + start + j).toNat, (l.store_at + start + k).toNat,
   (l.watch_block_at + (node ^^^ 1)).toNat,
   (if prev == SAT_NONE then l.watch_head_at + falsified else l.watch_next_at + prev).toNat,
   (l.watch_next_at + node).toNat, (l.watch_head_at + literal l mem start j).toNat]

theorem relocate_frame (l : SatLayout) (mem : Array UInt32) (f prev node next k start j : UInt32)
    (i : Nat) (outside : i ∉ writeSlots l mem f prev node k start j) :
    (relocate l mem f prev node next k start j)[i]? = mem[i]? := by
  simp [writeSlots] at outside
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := outside
  by_cases head : prev = SAT_NONE <;> simp [head] at h4 <;>
    simp [relocate, head, Array.getElem?_setIfInBounds_ne (Ne.symm h1),
      Array.getElem?_setIfInBounds_ne (Ne.symm h2), Array.getElem?_setIfInBounds_ne (Ne.symm h3),
      Array.getElem?_setIfInBounds_ne (Ne.symm h4), Array.getElem?_setIfInBounds_ne (Ne.symm h5),
      Array.getElem?_setIfInBounds_ne (Ne.symm h6)]

end Oak.SATPropagation.WatchSearch
