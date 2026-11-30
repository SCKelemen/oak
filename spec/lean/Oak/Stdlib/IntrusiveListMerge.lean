import Oak.Stdlib.IntrusiveListLoops

/-!
# Oak.Stdlib.IntrusiveListMerge — `list_merge` on the extraction

`list_merge links keys dst src` (stdlib/intrusive_list.oak) merges list
`src` into list `dst` by `keys[index]` and leaves `src` empty. The model
is `merge`: the stable two-way merge that takes the head of the second
sequence only when its key is strictly less than the key of the head of
the first.

## What is proved

- `list_merge_spec`: for every hook array whose size fits `u32` and two
  lists with no hook in common, each satisfying the invariant of one list
  (`ValidAt`), with fuel above the sum of the lengths: `list_merge`
  returns an array in which `dst` satisfies `ValidAt` for
  `merge key as bs`, `src` is the empty list, and every hook outside the
  two lists is untouched. Neither sortedness nor a bound on the keys array
  is assumed: a key read out of range is the default 0 of the extraction
  (the compiled code traps there instead).
- `list_merge_refines`: on a ring structure the result is a ring
  structure and every list with another sentinel denotes what it did.
- `merge_sorted`, `merge_perm`, `mem_merge`: the model on sorted inputs is
  sorted, and it is a permutation of the two sequences.
- `merge_self_empties` (evaluated by the kernel): with `dst = src` the
  list is left empty and its elements are in no list; the package does
  not check that the two lists differ.
-/

namespace Oak.Stdlib.Intrusive.ListMerge

open Oak.Stdlib.IntrusiveRing
open Oak.Stdlib.Intrusive
open Oak.Stdlib.Intrusive.ListLoops

/-! ## The model -/

/-- The stable merge: on a tie the element of the first sequence goes
first. -/
def merge (key : Nat → UInt64) : List Nat → List Nat → List Nat
  | [], bs => bs
  | a :: as, [] => a :: as
  | a :: as, b :: bs =>
    if key b < key a then b :: merge key (a :: as) bs else a :: merge key as (b :: bs)
termination_by as bs => as.length + bs.length

theorem merge_nil_left (key : Nat → UInt64) (bs : List Nat) : merge key [] bs = bs := by
  rw [merge]

theorem merge_nil_right (key : Nat → UInt64) (as : List Nat) : merge key as [] = as := by
  cases as <;> rw [merge]

theorem merge_cons_cons (key : Nat → UInt64) (a b : Nat) (as bs : List Nat) :
    merge key (a :: as) (b :: bs) =
      if key b < key a then b :: merge key (a :: as) bs else a :: merge key as (b :: bs) := by
  rw [merge]

/-- Induction along the recursion of `merge`. -/
theorem merge_induction {motive : List Nat → List Nat → Prop} (key : Nat → UInt64)
    (nil_left : ∀ bs, motive [] bs) (nil_right : ∀ a as, motive (a :: as) [])
    (take_b : ∀ a as b bs, key b < key a → motive (a :: as) bs → motive (a :: as) (b :: bs))
    (take_a : ∀ a as b bs, ¬key b < key a → motive as (b :: bs) → motive (a :: as) (b :: bs)) :
    ∀ as bs, motive as bs := by
  have key' : ∀ (n : Nat) (as bs : List Nat), as.length + bs.length ≤ n → motive as bs := by
    intro n
    induction n with
    | zero =>
      intro as bs h
      cases as with
      | nil => exact nil_left bs
      | cons a as => simp at h
    | succ n ih =>
      intro as bs h
      cases as with
      | nil => exact nil_left bs
      | cons a as =>
        cases bs with
        | nil => exact nil_right a as
        | cons b bs =>
          simp only [List.length_cons] at h
          by_cases c : key b < key a
          · exact take_b a as b bs c (ih _ _ (by simp only [List.length_cons]; omega))
          · exact take_a a as b bs c (ih _ _ (by simp only [List.length_cons]; omega))
  exact fun as bs => key' _ as bs (Nat.le_refl _)

theorem mem_merge (key : Nat → UInt64) (x : Nat) :
    ∀ as bs, x ∈ merge key as bs ↔ x ∈ as ∨ x ∈ bs := by
  refine merge_induction key ?_ ?_ ?_ ?_
  · intro bs
    simp [merge_nil_left]
  · intro a as
    simp [merge_nil_right]
  · intro a as b bs c ih
    rw [merge_cons_cons, if_pos c, List.mem_cons, ih]
    simp only [List.mem_cons]
    grind
  · intro a as b bs c ih
    rw [merge_cons_cons, if_neg c, List.mem_cons, ih]
    simp only [List.mem_cons]
    grind

/-- The merge is a permutation of the two sequences. -/
theorem merge_perm (key : Nat → UInt64) : ∀ as bs, (merge key as bs).Perm (as ++ bs) := by
  refine merge_induction key ?_ ?_ ?_ ?_
  · intro bs
    rw [merge_nil_left]
    exact List.Perm.refl _
  · intro a as
    rw [merge_nil_right, List.append_nil]
  · intro a as b bs c ih
    rw [merge_cons_cons, if_pos c]
    exact (List.Perm.cons b ih).trans List.perm_middle.symm
  · intro a as b bs c ih
    rw [merge_cons_cons, if_neg c]
    exact List.Perm.cons a ih

/-- Non-decreasing keys along a sequence. -/
def Sorted (key : Nat → UInt64) (l : List Nat) : Prop := l.Pairwise (fun x y => key x ≤ key y)

/-- The merge of two sorted sequences is sorted. -/
theorem merge_sorted (key : Nat → UInt64) :
    ∀ as bs, Sorted key as → Sorted key bs → Sorted key (merge key as bs) := by
  refine merge_induction key ?_ ?_ ?_ ?_
  · intro bs _ hb
    rw [merge_nil_left]
    exact hb
  · intro a as ha _
    rw [merge_nil_right]
    exact ha
  · intro a as b bs c ih ha hb
    rw [merge_cons_cons, if_pos c]
    have hb' := List.pairwise_cons.mp hb
    have ha' := List.pairwise_cons.mp ha
    refine List.pairwise_cons.mpr ⟨fun x hx => ?_, ih ha hb'.2⟩
    rcases (mem_merge key x _ _).mp hx with h | h
    · rcases List.mem_cons.mp h with e | e
      · rw [e]
        exact UInt64.le_of_lt c
      · exact UInt64.le_trans (UInt64.le_of_lt c) (ha'.1 x e)
    · exact hb'.1 x h
  · intro a as b bs c ih ha hb
    rw [merge_cons_cons, if_neg c]
    have hb' := List.pairwise_cons.mp hb
    have ha' := List.pairwise_cons.mp ha
    have hab : key a ≤ key b := UInt64.not_lt.mp c
    refine List.pairwise_cons.mpr ⟨fun x hx => ?_, ih ha'.2 hb⟩
    rcases (mem_merge key x _ _).mp hx with h | h
    · exact ha'.1 x h
    · rcases List.mem_cons.mp h with e | e
      · rw [e]
        exact hab
      · exact UInt64.le_trans hab (hb'.1 x e)

/-! ## Doubly linked chains -/

/-- `DChain N P a xs`: the walk `a → x₁ → … → xₙ` holds in `N` and each
step is undone by `P`. -/
def DChain (N P : Nat → Nat) : Nat → List Nat → Prop
  | _, [] => True
  | a, x :: xs => N a = x ∧ P x = a ∧ DChain N P x xs

theorem dchain_append (N P : Nat → Nat) : ∀ (xs : List Nat) (a y : Nat) (ys : List Nat),
    DChain N P a (xs ++ y :: ys) ↔
      DChain N P a xs ∧ N (lastOf a xs) = y ∧ P y = lastOf a xs ∧ DChain N P y ys := by
  intro xs
  induction xs with
  | nil =>
    intro a y ys
    exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | cons x xs ih =>
    intro a y ys
    constructor
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨g1, g2, g3, g4⟩ := (ih x y ys).mp h3
      exact ⟨⟨h1, h2, g1⟩, g2, g3, g4⟩
    · rintro ⟨⟨h1, h2, g1⟩, g2, g3, g4⟩
      exact ⟨h1, h2, (ih x y ys).mpr ⟨g1, g2, g3, g4⟩⟩

/-- A doubly linked chain survives an update that leaves the `next` of all
its hooks but the last, and the `prev` of all but the first, alone. -/
theorem dchain_congr {N P N' P' : Nat → Nat} : ∀ (xs : List Nat) (a : Nat), (a :: xs).Nodup →
    (∀ x, x ∈ a :: xs → x ≠ lastOf a xs → N' x = N x) → (∀ x, x ∈ xs → P' x = P x) →
    DChain N P a xs → DChain N' P' a xs := by
  intro xs
  induction xs with
  | nil => intro _ _ _ _ _; trivial
  | cons y xs ih =>
    intro a hnd hN hP h
    have hnd' := List.nodup_cons.mp hnd
    have hne : a ≠ lastOf a (y :: xs) := by
      intro e
      apply hnd'.1
      rw [e]
      exact lastOf_mem_cons y xs
    refine ⟨?_, ?_, ih y hnd'.2 (fun x hx hne => hN x (List.mem_cons_of_mem _ hx) hne)
      (fun x hx => hP x (List.mem_cons_of_mem _ hx)) h.2.2⟩
    · rw [hN a (by simp) hne]
      exact h.1
    · rw [hP y (by simp)]
      exact h.2.1

/-- A doubly linked chain that ends at `e` is a walk to `e` on which `P`
undoes every step. -/
theorem dchain_cycle {N P : Nat → Nat} : ∀ (ys : List Nat) (a e : Nat),
    DChain N P a (ys ++ [e]) →
    Chain N a ys ∧ N (lastOf a ys) = e ∧ P e = lastOf a ys ∧ ∀ x, x ∈ a :: ys → P (N x) = x := by
  intro ys
  induction ys with
  | nil =>
    intro a e h
    have h1 : N a = e := h.1
    have h2 : P e = a := h.2.1
    refine ⟨trivial, h1, h2, fun x hx => ?_⟩
    have : x = a := by simpa using hx
    subst this
    rw [h1]
    exact h2
  | cons y ys ih =>
    intro a e h
    have h1 : N a = y := h.1
    have h2 : P y = a := h.2.1
    obtain ⟨c, cl, pe, hp⟩ := ih y e h.2.2
    refine ⟨⟨h1, c⟩, cl, pe, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with e | e
    · rw [e, h1]
      exact h2
    · exact hp x e

/-- The converse of `dchain_cycle`. -/
theorem dchain_of_chain {N P : Nat → Nat} : ∀ (ys : List Nat) (a e : Nat), Chain N a ys →
    N (lastOf a ys) = e → (∀ x, x ∈ a :: ys → P (N x) = x) → DChain N P a (ys ++ [e]) := by
  intro ys
  induction ys with
  | nil =>
    intro a e _ hcl hp
    have h1 : N a = e := hcl
    have := hp a (by simp)
    rw [h1] at this
    exact ⟨h1, this, trivial⟩
  | cons y ys ih =>
    intro a e hch hcl hp
    have := hp a (by simp)
    rw [hch.1] at this
    exact ⟨hch.1, this, ih y e hch.2 hcl (fun x hx => hp x (List.mem_cons_of_mem _ hx))⟩

/-! ## The two stores of one link -/

/-- `next[t] = x; prev[x] = t`. -/
def link2 (cur : Array Link) (t x : UInt32) : Array Link :=
  let l1 := cur.setIfInBounds t.toNat { (cur.getD t.toNat default) with next := x }
  l1.setIfInBounds x.toNat { (l1.getD x.toNat default) with prev := t }

@[simp] theorem link2_size (cur : Array Link) (t x : UInt32) : (link2 cur t x).size = cur.size := by
  simp [link2]

theorem nextOf_link2 {cur : Array Link} {t x : UInt32} (ht : t.toNat < cur.size) (j : Nat) :
    nextOf (link2 cur t x) j = if j = t.toNat then x.toNat else nextOf cur j := by
  simp only [link2, nextOf_set, getD_next, Array.size_setIfInBounds]
  by_cases c0 : j = t.toNat
  · subst c0
    ring_cases
  · by_cases c1 : j = x.toNat
    · subst c1
      ring_cases
    · ring_cases

theorem prevOf_link2 {cur : Array Link} {t x : UInt32} (hx : x.toNat < cur.size) (j : Nat) :
    prevOf (link2 cur t x) j = if j = x.toNat then t.toNat else prevOf cur j := by
  simp only [link2, prevOf_set, getD_prev, Array.size_setIfInBounds]
  by_cases c0 : j = x.toNat
  · subst c0
    ring_cases
  · by_cases c1 : j = t.toNat
    · subst c1
      ring_cases
    · ring_cases

theorem getD_link2 {cur : Array Link} {t x : UInt32} {j : Nat} (h1 : j ≠ t.toNat)
    (h2 : j ≠ x.toNat) : (link2 cur t x).getD j default = cur.getD j default := by
  simp only [link2, getD_set]
  ring_cases

/-! ## The invariant of the loop -/

/-- Closes side goals about distinctness and membership of hooks: expand
`Nodup` and membership of appended lists everywhere, then `grind`. -/
macro "hooks_tac" : tactic =>
  `(tactic| (simp only [List.cons_append, List.nil_append, List.append_nil, List.nodup_cons,
      List.nodup_append, List.nodup_nil, List.mem_append, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, List.append_assoc] at *; grind))

theorem lastOf_snoc (a e : Nat) (xs : List Nat) : lastOf a (xs ++ [e]) = e := by
  rw [lastOf_append]
  rfl

/-- The part of a list not yet merged: `h` is its first hook, or the end
`e` when it is empty, and the hooks are doubly linked up to `e`. -/
def Rem (N P : Nat → Nat) (h e : Nat) : List Nat → Prop
  | [] => h = e
  | x :: r => h = x ∧ DChain N P x (r ++ [e])

/-- Appending `x` to the merged prefix. -/
theorem pre_step {N P N' P' : Nat → Nat} {d t x : Nat} {done : List Nat}
    (hnd : (d :: done).Nodup) (hx : x ∉ d :: done) (ht : t = lastOf d done)
    (hN : ∀ j, N' j = if j = t then x else N j) (hP : ∀ j, P' j = if j = x then t else P j)
    (h : DChain N P d done) : DChain N' P' d (done ++ [x]) := by
  refine (dchain_append N' P' done d x []).mpr ⟨dchain_congr done d hnd (fun j _ hne => ?_)
    (fun j hj => ?_) h, ?_, ?_, trivial⟩
  · have hjt : j ≠ t := by rw [ht]; exact hne
    rw [hN, if_neg hjt]
  · have hjx : j ≠ x := fun e => hx (e ▸ List.mem_cons_of_mem _ hj)
    rw [hP, if_neg hjx]
  · rw [hN, ← ht, if_pos rfl]
  · rw [hP, if_pos rfl, ht]

/-- A remaining part none of whose hooks is taken stays one. -/
theorem rem_keep {N P N' P' : Nat → Nat} {h e t x : Nat} {zs : List Nat}
    (hnd : (zs ++ [e]).Nodup) (hx : x ∉ zs ++ [e]) (ht : t ∉ zs)
    (hN : ∀ j, N' j = if j = t then x else N j) (hP : ∀ j, P' j = if j = x then t else P j)
    (hr : Rem N P h e zs) : Rem N' P' h e zs := by
  cases zs with
  | nil => exact hr
  | cons z r =>
    refine ⟨hr.1, dchain_congr (r ++ [e]) z hnd (fun j hj hne => ?_) (fun j hj => ?_) hr.2⟩
    · rw [lastOf_snoc] at hne
      have hjt : j ≠ t := by
        intro e1
        subst e1
        hooks_tac
      rw [hN, if_neg hjt]
    · have hjx : j ≠ x := by
        intro e1
        subst e1
        hooks_tac
      rw [hP, if_neg hjx]

/-- The remaining part after its first hook is taken. -/
theorem rem_pop {N P N' P' : Nat → Nat} {h e t x : Nat} {r : List Nat}
    (hnd : (x :: r ++ [e]).Nodup) (ht : t ∉ x :: r)
    (hN : ∀ j, N' j = if j = t then x else N j) (hP : ∀ j, P' j = if j = x then t else P j)
    (hr : Rem N P h e (x :: r)) : Rem N' P' (N' x) e r := by
  have hxt : x ≠ t := fun e1 => ht (by simp [e1])
  have h2 := hr.2
  cases r with
  | nil =>
    show N' x = e
    rw [hN, if_neg hxt]
    exact h2.1
  | cons z r =>
    have hnd' : (z :: (r ++ [e])).Nodup := (List.nodup_cons.mp hnd).2
    refine ⟨?_, dchain_congr (r ++ [e]) z hnd' (fun j hj hne => ?_) (fun j hj => ?_) h2.2.2⟩
    · rw [hN, if_neg hxt]
      exact h2.1
    · rw [lastOf_snoc] at hne
      have hjt : j ≠ t := by
        intro e1
        subst e1
        hooks_tac
      rw [hN, if_neg hjt]
    · have hjx : j ≠ x := by
        intro e1
        subst e1
        hooks_tac
      rw [hP, if_neg hjx]

/-- The state of the loop of `list_merge`: `done` is the merged prefix
linked after `dst` and ending at `tail`; `as` and `bs` are what is left of
the two lists, starting at `a` and `b`; all hooks are distinct, in range
and among `H`; hooks outside `H` are as in `links`. -/
structure Inv (links cur : Array Link) (H : List Nat) (dst src : Nat) (done as bs : List Nat)
    (a b tail : Nat) : Prop where
  size : cur.size = links.size
  frame : ∀ j, j ∉ H → cur.getD j default = links.getD j default
  sub : ∀ x, x ∈ dst :: (done ++ as) ++ src :: bs → x ∈ H
  lt : ∀ x, x ∈ H → x < links.size
  nodup : (dst :: (done ++ as) ++ src :: bs).Nodup
  pre : DChain (nextOf cur) (prevOf cur) dst done
  tail : tail = lastOf dst done
  ra : Rem (nextOf cur) (prevOf cur) a dst as
  rb : Rem (nextOf cur) (prevOf cur) b src bs

theorem Inv.tail_mem {links cur : Array Link} {H : List Nat} {dst src : Nat}
    {done as bs : List Nat} {a b tail : Nat} (h : Inv links cur H dst src done as bs a b tail) :
    tail ∈ dst :: done := by
  rw [h.tail]
  exact lastOf_mem_cons dst done

/-- Taking the first hook of `as`. -/
theorem Inv.step_a {links cur : Array Link} {H : List Nat} {dst src x : Nat}
    {done as bs : List Nat} {a b tail : Nat} {t xu : UInt32}
    (h : Inv links cur H dst src done (x :: as) bs a b tail) (ht : t.toNat = tail)
    (hx : xu.toNat = x) :
    Inv links (link2 cur t xu) H dst src (done ++ [x]) as bs (nextOf (link2 cur t xu) x) b x := by
  have htm := h.tail_mem
  have hnd := h.nodup
  have hsub := h.sub
  have htl : t.toNat < cur.size := by
    rw [h.size, ht]
    exact h.lt _ (hsub _ (by hooks_tac))
  have hxl : xu.toNat < cur.size := by
    rw [h.size, hx]
    exact h.lt _ (hsub _ (by hooks_tac))
  have hN : ∀ j, nextOf (link2 cur t xu) j = if j = tail then x else nextOf cur j := by
    intro j
    rw [nextOf_link2 htl, ht, hx]
  have hP : ∀ j, prevOf (link2 cur t xu) j = if j = x then tail else prevOf cur j := by
    intro j
    rw [prevOf_link2 hxl, ht, hx]
  refine ⟨by rw [link2_size]; exact h.size, fun j hj => ?_, fun y hy => hsub y (by hooks_tac),
    h.lt, by hooks_tac, pre_step (by hooks_tac) (by hooks_tac) h.tail hN hP h.pre,
    (lastOf_snoc dst x done).symm, rem_pop (by hooks_tac) (by hooks_tac) hN hP h.ra,
    rem_keep (by hooks_tac) (by hooks_tac) (by hooks_tac) hN hP h.rb⟩
  have h1 : j ≠ t.toNat := by
    intro e
    exact hj (hsub _ (by rw [e, ht]; hooks_tac))
  have h2 : j ≠ xu.toNat := by
    intro e
    exact hj (hsub _ (by rw [e, hx]; hooks_tac))
  rw [getD_link2 h1 h2]
  exact h.frame j hj

/-- Taking the first hook of `bs`. -/
theorem Inv.step_b {links cur : Array Link} {H : List Nat} {dst src y : Nat}
    {done as bs : List Nat} {a b tail : Nat} {t yu : UInt32}
    (h : Inv links cur H dst src done as (y :: bs) a b tail) (ht : t.toNat = tail)
    (hy : yu.toNat = y) :
    Inv links (link2 cur t yu) H dst src (done ++ [y]) as bs a (nextOf (link2 cur t yu) y) y := by
  have htm := h.tail_mem
  have hnd := h.nodup
  have hsub := h.sub
  have htl : t.toNat < cur.size := by
    rw [h.size, ht]
    exact h.lt _ (hsub _ (by hooks_tac))
  have hyl : yu.toNat < cur.size := by
    rw [h.size, hy]
    exact h.lt _ (hsub _ (by hooks_tac))
  have hN : ∀ j, nextOf (link2 cur t yu) j = if j = tail then y else nextOf cur j := by
    intro j
    rw [nextOf_link2 htl, ht, hy]
  have hP : ∀ j, prevOf (link2 cur t yu) j = if j = y then tail else prevOf cur j := by
    intro j
    rw [prevOf_link2 hyl, ht, hy]
  refine ⟨by rw [link2_size]; exact h.size, fun j hj => ?_, fun z hz => hsub z (by hooks_tac),
    h.lt, by hooks_tac, pre_step (by hooks_tac) (by hooks_tac) h.tail hN hP h.pre,
    (lastOf_snoc dst y done).symm, rem_keep (by hooks_tac) (by hooks_tac) (by hooks_tac) hN hP h.ra,
    rem_pop (by hooks_tac) (by hooks_tac) hN hP h.rb⟩
  have h1 : j ≠ t.toNat := by
    intro e
    exact hj (hsub _ (by rw [e, ht]; hooks_tac))
  have h2 : j ≠ yu.toNat := by
    intro e
    exact hj (hsub _ (by rw [e, hy]; hooks_tac))
  rw [getD_link2 h1 h2]
  exact h.frame j hj

/-! ## The loop -/

/-- The key of a hook: `keys[index]`, 0 out of range. -/
def keyOf (keys : Array UInt64) (j : Nat) : UInt64 := keys.getD j 0

/-- One iteration of the loop of `list_merge`. -/
theorem merge_eq (cur : Array Link) (keys : Array UInt64) (dst src a b tail : UInt32) (fuel : Nat) :
    list_merge.loop1 cur keys dst src a b tail (fuel + 1) =
      if a ≠ dst ∧ b ≠ src then
        if keyOf keys b.toNat < keyOf keys a.toNat then
          list_merge.loop1 (link2 cur tail b) keys dst src a
            ((link2 cur tail b).getD b.toNat default).next b fuel
        else
          list_merge.loop1 (link2 cur tail a) keys dst src
            ((link2 cur tail a).getD a.toNat default).next b a fuel
      else some (cur, a, b, tail) := by
  rw [list_merge.loop1]
  by_cases h1 : a = dst
  · simp [h1]
  · by_cases h2 : b = src
    · simp [h2]
    · have hc : (a != dst && b != src) = true := by simp [h1, h2]
      have hc' : a ≠ dst ∧ b ≠ src := ⟨h1, h2⟩
      rw [if_pos hc, if_pos hc']
      by_cases h3 : keyOf keys b.toNat < keyOf keys a.toNat
      · have h3' : decide (keys.getD b.toNat 0 < keys.getD a.toNat 0) = true := decide_eq_true h3
        rw [if_pos h3', if_pos h3]
        rfl
      · have h3' : ¬(decide (keys.getD b.toNat 0 < keys.getD a.toNat 0) = true) :=
          fun hd => h3 (of_decide_eq_true hd)
        rw [if_neg h3', if_neg h3]
        rfl

/-- The loop of `list_merge`: it stops with one of the two lists used up,
and what it has linked followed by the merge of what is left is the merge
of what it started with. -/
theorem merge_loop (links : Array Link) (keys : Array UInt64) (H : List Nat) (dst src : UInt32) :
    ∀ (n : Nat) (done as bs : List Nat) (cur : Array Link) (a b tail : UInt32) (fuel : Nat),
    as.length + bs.length ≤ n → n < fuel →
    Inv links cur H dst.toNat src.toNat done as bs a.toNat b.toNat tail.toNat →
    ∃ out a' b' tail' done' as' bs',
      list_merge.loop1 cur keys dst src a b tail fuel = some (out, a', b', tail') ∧
      Inv links out H dst.toNat src.toNat done' as' bs' a'.toNat b'.toNat tail'.toNat ∧
      (as' = [] ∨ bs' = []) ∧
      done' ++ merge (keyOf keys) as' bs' = done ++ merge (keyOf keys) as bs := by
  intro n
  induction n with
  | zero =>
    intro done as bs cur a b tail fuel hn hf h
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have has : as = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst has
    have ha : a = dst := UInt32.toNat_inj.mp h.ra
    rw [merge_eq, if_neg (fun hc => hc.1 ha)]
    exact ⟨cur, a, b, tail, done, [], bs, rfl, h, Or.inl rfl, rfl⟩
  | succ n ih =>
    intro done as bs cur a b tail fuel hn hf h
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    cases as with
    | nil =>
      have ha : a = dst := UInt32.toNat_inj.mp h.ra
      rw [merge_eq, if_neg (fun hc => hc.1 ha)]
      exact ⟨cur, a, b, tail, done, [], bs, rfl, h, Or.inl rfl, rfl⟩
    | cons x as =>
      cases bs with
      | nil =>
        have hb : b = src := UInt32.toNat_inj.mp h.rb
        rw [merge_eq, if_neg (fun hc => hc.2 hb)]
        exact ⟨cur, a, b, tail, done, x :: as, [], rfl, h, Or.inr rfl, rfl⟩
      | cons y bs =>
        simp only [List.length_cons] at hn
        have hax : a.toNat = x := h.ra.1
        have hby : b.toNat = y := h.rb.1
        have hnd := h.nodup
        have ha : a ≠ dst := by
          intro e
          rw [e] at hax
          hooks_tac
        have hb : b ≠ src := by
          intro e
          rw [e] at hby
          hooks_tac
        have hkey : keyOf keys b.toNat < keyOf keys a.toNat ↔ keyOf keys y < keyOf keys x := by
          rw [hax, hby]
        rw [merge_eq, if_pos ⟨ha, hb⟩, merge_cons_cons]
        by_cases c : keyOf keys b.toNat < keyOf keys a.toNat
        · rw [if_pos c, if_pos (hkey.mp c)]
          have hstep := h.step_b (t := tail) (yu := b) rfl hby
          obtain ⟨out, a', b', tail', done', as', bs', e, hinv, hor, hm⟩ :=
            ih (done ++ [y]) (x :: as) bs (link2 cur tail b) a
              ((link2 cur tail b).getD b.toNat default).next b f
              (by simp only [List.length_cons]; omega) (by omega)
              (by rw [hby]; exact hstep)
          exact ⟨out, a', b', tail', done', as', bs', e, hinv, hor, by rw [hm]; simp⟩
        · rw [if_neg c, if_neg (fun hc => c (hkey.mpr hc))]
          have hstep := h.step_a (t := tail) (xu := a) rfl hax
          obtain ⟨out, a', b', tail', done', as', bs', e, hinv, hor, hm⟩ :=
            ih (done ++ [x]) as (y :: bs) (link2 cur tail a)
              ((link2 cur tail a).getD a.toNat default).next b a f
              (by simp only [List.length_cons]; omega) (by omega)
              (by rw [hax]; exact hstep)
          exact ⟨out, a', b', tail', done', as', bs', e, hinv, hor, by rw [hm]; simp⟩

/-! ## After the loop -/

/-- The stores of `list_merge` after its loop. -/
def finishArr (cur : Array Link) (dst src a b tail : UInt32) : Array Link :=
  (if b != src then link2 (link2 cur tail b) (cur.getD src.toNat default).prev dst
    else link2 cur tail a).setIfInBounds src.toNat ({ next := src, prev := src } : Link)

theorem list_merge_eq (links : Array Link) (keys : Array UInt64) (dst src : UInt32) (fuel : Nat) :
    list_merge links keys dst src fuel =
      (list_merge.loop1 links keys dst src (links.getD dst.toNat default).next
        (links.getD src.toNat default).next dst fuel).bind
        (fun r => some ((), finishArr r.1 dst src r.2.1 r.2.2.1 r.2.2.2)) := by
  unfold list_merge
  dsimp only
  generalize list_merge.loop1 links keys dst src (links.getD dst.toNat default).next
    (links.getD src.toNat default).next dst fuel = res
  cases res with
  | none => rfl
  | some r =>
    obtain ⟨c, a, b, t⟩ := r
    cases hbb : (b != src)
    · simp only [bind, Option.bind, pure, finishArr, hbb, Bool.false_eq_true, ↓reduceIte]
      rfl
    · simp only [bind, Option.bind, pure, finishArr, hbb, ↓reduceIte]
      rfl

/-- The rest of the first list is linked after the merged prefix: the
walk from `d` through `done` and `zs` back to `d` is doubly linked. -/
theorem close_rem {N P N' P' : Nat → Nat} {d s t h : Nat} {done zs : List Nat}
    (hnd : (d :: (done ++ zs)).Nodup) (hs : s ∉ d :: (done ++ zs)) (ht : t = lastOf d done)
    (hpre : DChain N P d done) (hr : Rem N P h d zs)
    (hN : ∀ j, j ≠ s → N' j = if j = t then h else N j)
    (hP : ∀ j, j ≠ s → P' j = if j = h then t else P j) :
    DChain N' P' d (done ++ zs ++ [d]) := by
  have htm : t ∈ d :: done := ht ▸ lastOf_mem_cons d done
  have hts : t ≠ s := by
    intro e
    subst e
    hooks_tac
  cases zs with
  | nil =>
    have hh : h = d := hr
    subst hh
    have hds : h ≠ s := by
      intro e
      subst e
      hooks_tac
    rw [List.append_nil]
    refine (dchain_append N' P' done h h []).mpr ⟨dchain_congr done h (by hooks_tac)
      (fun j hj hne => ?_) (fun j hj => ?_) hpre, ?_, ?_, trivial⟩
    · have hjs : j ≠ s := by
        intro e
        subst e
        hooks_tac
      have hjt : j ≠ t := by rw [ht]; exact hne
      rw [hN j hjs, if_neg hjt]
    · have hjs : j ≠ s := by
        intro e
        subst e
        hooks_tac
      have hjh : j ≠ h := by
        intro e
        subst e
        hooks_tac
      rw [hP j hjs, if_neg hjh]
    · rw [← ht, hN t hts, if_pos rfl]
    · rw [hP h hds, if_pos rfl, ht]
  | cons x r =>
    obtain ⟨hh, hch⟩ := hr
    subst hh
    have hxs : h ≠ s := by
      intro e
      subst e
      hooks_tac
    rw [List.append_assoc]
    refine (dchain_append N' P' done d h (r ++ [d])).mpr ⟨dchain_congr done d (by hooks_tac)
      (fun j hj hne => ?_) (fun j hj => ?_) hpre, ?_, ?_,
      dchain_congr (r ++ [d]) h (by hooks_tac) (fun j hj hne => ?_) (fun j hj => ?_) hch⟩
    · have hjs : j ≠ s := by
        intro e
        subst e
        hooks_tac
      have hjt : j ≠ t := by rw [ht]; exact hne
      rw [hN j hjs, if_neg hjt]
    · have hjs : j ≠ s := by
        intro e
        subst e
        hooks_tac
      have hjh : j ≠ h := by
        intro e
        subst e
        hooks_tac
      rw [hP j hjs, if_neg hjh]
    · rw [← ht, hN t hts, if_pos rfl]
    · rw [hP h hxs, if_pos rfl, ht]
    · rw [lastOf_snoc] at hne
      have hjs : j ≠ s := by
        intro e
        subst e
        hooks_tac
      have hjt : j ≠ t := by
        intro e
        subst e
        hooks_tac
      rw [hN j hjs, if_neg hjt]
    · have hjs : j ≠ s := by
        intro e
        subst e
        hooks_tac
      have hjh : j ≠ h := by
        intro e
        subst e
        hooks_tac
      rw [hP j hjs, if_neg hjh]

/-- The rest of the second list is linked after the merged prefix and its
last hook `l` back to `d`. -/
theorem close_rem2 {N P N' P' : Nat → Nat} {d s t y l : Nat} {done r : List Nat}
    (hnd : (d :: (done ++ y :: r)).Nodup) (hs : s ∉ d :: (done ++ y :: r))
    (ht : t = lastOf d done) (hl : l = lastOf y r)
    (hpre : DChain N P d done) (hch : DChain N P y (r ++ [s]))
    (hN : ∀ j, j ≠ s → N' j = if j = l then d else if j = t then y else N j)
    (hP : ∀ j, j ≠ s → P' j = if j = d then l else if j = y then t else P j) :
    DChain N' P' d (done ++ y :: r ++ [d]) := by
  have htm : t ∈ d :: done := ht ▸ lastOf_mem_cons d done
  have hlm : l ∈ y :: r := hl ▸ lastOf_mem_cons y r
  have hts : t ≠ s := by
    intro e
    subst e
    hooks_tac
  have hls : l ≠ s := by
    intro e
    subst e
    hooks_tac
  have hds : d ≠ s := by
    intro e
    subst e
    hooks_tac
  have hys : y ≠ s := by
    intro e
    subst e
    hooks_tac
  have htl : t ≠ l := by
    intro e
    subst e
    hooks_tac
  have hyd : y ≠ d := by
    intro e
    subst e
    hooks_tac
  have hyr := ((dchain_append N P r y s []).mp hch).1
  rw [List.append_assoc]
  refine (dchain_append N' P' done d y (r ++ [d])).mpr ⟨dchain_congr done d (by hooks_tac)
    (fun j hj hne => ?_) (fun j hj => ?_) hpre, ?_, ?_,
    (dchain_append N' P' r y d []).mpr ⟨dchain_congr r y (by hooks_tac)
      (fun j hj hne => ?_) (fun j hj => ?_) hyr, ?_, ?_, trivial⟩⟩
  · have hjs : j ≠ s := by
      intro e
      subst e
      hooks_tac
    have hjt : j ≠ t := by rw [ht]; exact hne
    have hjl : j ≠ l := by
      intro e
      subst e
      hooks_tac
    rw [hN j hjs, if_neg hjl, if_neg hjt]
  · have hjs : j ≠ s := by
      intro e
      subst e
      hooks_tac
    have hjd : j ≠ d := by
      intro e
      subst e
      hooks_tac
    have hjy : j ≠ y := by
      intro e
      subst e
      hooks_tac
    rw [hP j hjs, if_neg hjd, if_neg hjy]
  · rw [← ht, hN t hts, if_neg htl, if_pos rfl]
  · rw [hP y hys, if_neg hyd, if_pos rfl, ht]
  · have hjs : j ≠ s := by
      intro e
      subst e
      hooks_tac
    have hjl : j ≠ l := by rw [hl]; exact hne
    have hjt : j ≠ t := by
      intro e
      subst e
      hooks_tac
    rw [hN j hjs, if_neg hjl, if_neg hjt]
  · have hjs : j ≠ s := by
      intro e
      subst e
      hooks_tac
    have hjd : j ≠ d := by
      intro e
      subst e
      hooks_tac
    have hjy : j ≠ y := by
      intro e
      subst e
      hooks_tac
    rw [hP j hjs, if_neg hjd, if_neg hjy]
  · rw [← hl, hN l hls, if_pos rfl]
  · rw [hP d hds, if_pos rfl, hl]

/-- A doubly linked walk from `s` back to `s` through distinct in-range
hooks is a list that satisfies the invariant of one list. -/
theorem validAt_of_dchain {out : Array Link} {s : Nat} {M : List Nat} (hs : s < out.size)
    (hd : DChain (nextOf out) (prevOf out) s (M ++ [s])) (hnd : (s :: M).Nodup)
    (hlt : ∀ x, x ∈ M → x < out.size) : ValidAt out s M := by
  obtain ⟨c, cl, _, hp⟩ := dchain_cycle M s s hd
  exact ⟨hs, ⟨c, cl, (List.nodup_cons.mp hnd).1, (List.nodup_cons.mp hnd).2⟩, hlt, hp⟩

/-- The stores after the loop close the ring of `dst` and empty `src`. -/
theorem Inv.finish {links cur : Array Link} {H : List Nat} {dst src a b tail : UInt32}
    {done as bs : List Nat} (key : Nat → UInt64)
    (h : Inv links cur H dst.toNat src.toNat done as bs a.toNat b.toNat tail.toNat)
    (hor : as = [] ∨ bs = []) :
    ValidAt (finishArr cur dst src a b tail) dst.toNat (done ++ merge key as bs) ∧
      nextOf (finishArr cur dst src a b tail) src.toNat = src.toNat ∧
      prevOf (finishArr cur dst src a b tail) src.toNat = src.toNat ∧
      (finishArr cur dst src a b tail).size = links.size ∧
      ∀ j, j ∉ H → (finishArr cur dst src a b tail).getD j default = links.getD j default := by
  have htm := h.tail_mem
  have hnd := h.nodup
  have hsub := h.sub
  have hlt : ∀ x, x ∈ dst.toNat :: (done ++ as) ++ src.toNat :: bs → x < cur.size := by
    intro x hx
    rw [h.size]
    exact h.lt x (hsub x hx)
  have hsl : src.toNat < cur.size := hlt _ (by hooks_tac)
  have hdl : dst.toNat < cur.size := hlt _ (by hooks_tac)
  have htl : tail.toNat < cur.size := hlt _ (by hooks_tac)
  have hsH : src.toNat ∈ H := hsub _ (by hooks_tac)
  have htH : tail.toNat ∈ H := hsub _ (by hooks_tac)
  have hdH : dst.toNat ∈ H := hsub _ (by hooks_tac)
  cases bs with
  | nil =>
    have hb : b = src := UInt32.toNat_inj.mp h.rb
    have hfin : finishArr cur dst src a b tail =
        (link2 cur tail a).setIfInBounds src.toNat ({ next := src, prev := src } : Link) := by
      simp [finishArr, hb]
    have haH : a.toNat ∈ H := by
      cases as with
      | nil =>
        have e : a.toNat = dst.toNat := h.ra
        rw [e]
        exact hdH
      | cons x r =>
        have e : a.toNat = x := h.ra.1
        rw [e]
        exact hsub _ (by hooks_tac)
    have hal : a.toNat < cur.size := by rw [h.size]; exact h.lt _ haH
    rw [hfin, merge_nil_right]
    have hN : ∀ j, j ≠ src.toNat →
        nextOf ((link2 cur tail a).setIfInBounds src.toNat ({ next := src, prev := src } : Link)) j =
          if j = tail.toNat then a.toNat else nextOf cur j := by
      intro j hj
      rw [nextOf_set, if_neg (fun hc => hj hc.1.symm), nextOf_link2 htl]
    have hP : ∀ j, j ≠ src.toNat →
        prevOf ((link2 cur tail a).setIfInBounds src.toNat ({ next := src, prev := src } : Link)) j =
          if j = a.toNat then tail.toNat else prevOf cur j := by
      intro j hj
      rw [prevOf_set, if_neg (fun hc => hj hc.1.symm), prevOf_link2 hal]
    have hnd' : (dst.toNat :: (done ++ as)).Nodup := by hooks_tac
    have hd := close_rem hnd' (by hooks_tac) h.tail h.pre h.ra hN hP
    refine ⟨validAt_of_dchain (by simpa using hdl) hd hnd' (fun x hx => ?_), ?_, ?_, ?_,
      fun j hj => ?_⟩
    · have := hlt x (by hooks_tac)
      simpa using this
    · rw [nextOf_set, if_pos ⟨rfl, by simpa using hsl⟩]
    · rw [prevOf_set, if_pos ⟨rfl, by simpa using hsl⟩]
    · simpa using h.size
    · have h1 : j ≠ src.toNat := fun e => hj (e ▸ hsH)
      have h2 : j ≠ tail.toNat := fun e => hj (e ▸ htH)
      have h3 : j ≠ a.toNat := fun e => hj (e ▸ haH)
      rw [getD_set, if_neg (fun hc => h1 hc.1.symm), getD_link2 h2 h3]
      exact h.frame j hj
  | cons y r =>
    have has : as = [] := by
      rcases hor with e | e
      · exact e
      · cases e
    subst has
    have hby : b.toNat = y := h.rb.1
    have hch : DChain (nextOf cur) (prevOf cur) y (r ++ [src.toNat]) := h.rb.2
    have hb : b ≠ src := by
      intro e
      rw [e] at hby
      hooks_tac
    have hbb : (b != src) = true := by simpa using hb
    have hlast : (cur.getD src.toNat default).prev.toNat = lastOf y r :=
      (dchain_cycle r y src.toNat hch).2.2.1
    have hfin : finishArr cur dst src a b tail =
        (link2 (link2 cur tail b) (cur.getD src.toNat default).prev dst).setIfInBounds src.toNat
          ({ next := src, prev := src } : Link) := by
      rw [finishArr, if_pos hbb]
    generalize (cur.getD src.toNat default).prev = last at hfin hlast
    have hlm : last.toNat ∈ y :: r := hlast ▸ lastOf_mem_cons y r
    have hlH : last.toNat ∈ H := hsub _ (by hooks_tac)
    have hbH : b.toNat ∈ H := hsub _ (by rw [hby]; hooks_tac)
    have hll : last.toNat < cur.size := by rw [h.size]; exact h.lt _ hlH
    have hbl : b.toNat < cur.size := by rw [h.size]; exact h.lt _ hbH
    rw [hfin, merge_nil_left]
    have hN : ∀ j, j ≠ src.toNat →
        nextOf ((link2 (link2 cur tail b) last dst).setIfInBounds src.toNat
          ({ next := src, prev := src } : Link)) j =
          if j = last.toNat then dst.toNat else if j = tail.toNat then y else nextOf cur j := by
      intro j hj
      rw [nextOf_set, if_neg (fun hc => hj hc.1.symm), nextOf_link2 (by simpa using hll),
        nextOf_link2 htl, hby]
    have hP : ∀ j, j ≠ src.toNat →
        prevOf ((link2 (link2 cur tail b) last dst).setIfInBounds src.toNat
          ({ next := src, prev := src } : Link)) j =
          if j = dst.toNat then last.toNat else if j = y then tail.toNat else prevOf cur j := by
      intro j hj
      rw [prevOf_set, if_neg (fun hc => hj hc.1.symm), prevOf_link2 (by simpa using hdl),
        prevOf_link2 hbl, hby]
    have hnd' : (dst.toNat :: (done ++ y :: r)).Nodup := by hooks_tac
    have hd := close_rem2 hnd' (by hooks_tac) h.tail hlast h.pre hch hN hP
    refine ⟨validAt_of_dchain (by simpa using hdl) hd hnd' (fun x hx => ?_), ?_, ?_, ?_,
      fun j hj => ?_⟩
    · have := hlt x (by hooks_tac)
      simpa using this
    · rw [nextOf_set, if_pos ⟨rfl, by simpa using hsl⟩]
    · rw [prevOf_set, if_pos ⟨rfl, by simpa using hsl⟩]
    · simpa using h.size
    · have h1 : j ≠ src.toNat := fun e => hj (e ▸ hsH)
      have h2 : j ≠ tail.toNat := fun e => hj (e ▸ htH)
      have h3 : j ≠ b.toNat := fun e => hj (e ▸ hbH)
      have h4 : j ≠ last.toNat := fun e => hj (e ▸ hlH)
      have h5 : j ≠ dst.toNat := fun e => hj (e ▸ hdH)
      rw [getD_set, if_neg (fun hc => h1 hc.1.symm), getD_link2 h4 h5, getD_link2 h2 h3]
      exact h.frame j hj

/-- A list that satisfies the invariant of one list is a remaining part
that starts at the sentinel's successor. -/
theorem rem_of_valid {links : Array Link} {s : Nat} {xs : List Nat} (hv : ValidAt links s xs) :
    Rem (nextOf links) (prevOf links) (nextOf links s) s xs := by
  cases xs with
  | nil => exact hv.list.close
  | cons x r =>
    exact ⟨hv.list.chain.1, dchain_of_chain r x s hv.list.chain.2 hv.list.close
      (fun z hz => hv.prev_next z (List.mem_cons_of_mem _ hz))⟩

/-- **`list_merge` is the stable merge.** For every hook array, every keys
array and two lists with no hook in common that each satisfy the invariant
of one list, with fuel above the sum of the lengths: the call returns an
array in which `dst` satisfies the invariant for `merge` of the two
sequences, `src` is empty, and every hook outside the two lists is
untouched. -/
theorem list_merge_spec {links : Array Link} (keys : Array UInt64) {dst src : UInt32}
    {as bs : List Nat} (hd : ValidAt links dst.toNat as) (hs : ValidAt links src.toNat bs)
    (hdisj : ∀ x, x ∈ dst.toNat :: as → x ∉ src.toNat :: bs) (fuel : Nat)
    (hf : as.length + bs.length < fuel) :
    ∃ out, list_merge links keys dst src fuel = some ((), out) ∧
      ValidAt out dst.toNat (merge (keyOf keys) as bs) ∧ ValidAt out src.toNat [] ∧
      out.size = links.size ∧
      ∀ j, j ∉ dst.toNat :: as ++ src.toNat :: bs → out.getD j default = links.getD j default := by
  have hinit : Inv links links (dst.toNat :: as ++ src.toNat :: bs) dst.toNat src.toNat [] as bs
      (links.getD dst.toNat default).next.toNat (links.getD src.toNat default).next.toNat
      dst.toNat := by
    refine ⟨rfl, fun _ _ => rfl, fun x hx => hx, fun x hx => ?_, ?_, trivial, rfl, rem_of_valid hd,
      rem_of_valid hs⟩
    · rcases List.mem_append.mp hx with e | e
      · rcases List.mem_cons.mp e with e | e
        · exact e ▸ hd.s_lt
        · exact hd.lt x e
      · rcases List.mem_cons.mp e with e | e
        · exact e ▸ hs.s_lt
        · exact hs.lt x e
    · exact List.nodup_append.mpr ⟨hd.list.nodup_cons, hs.list.nodup_cons,
        fun x hx y hy e => hdisj x hx (e ▸ hy)⟩
  obtain ⟨out, a', b', tail', done', as', bs', e, hinv, hor, hm⟩ :=
    merge_loop links keys _ dst src (as.length + bs.length) [] as bs links _ _ dst fuel
      (Nat.le_refl _) hf hinit
  obtain ⟨hv, hn, hp, hsize, hframe⟩ := hinv.finish (keyOf keys) hor
  rw [hm, List.nil_append] at hv
  refine ⟨finishArr out dst src a' b' tail', ?_, hv, ?_, hsize, hframe⟩
  · rw [list_merge_eq, e]
    rfl
  · refine ⟨by rw [hsize]; exact hs.s_lt, isList_nil.mpr hn, fun x hx => ?_, fun x hx => ?_⟩
    · cases hx
    · have : x = src.toNat := by simpa using hx
      subst this
      rw [hn]
      exact hp

/-- Links that are inverse bijections on a set of hooks closed under the
old links, and equal to the old links elsewhere, are a ring structure. -/
theorem wf_local {n : Nat} {N P N' P' : Nat → Nat} (h : WF n N P) {R : List Nat}
    (hc : ∀ x, x ∈ R → N x ∈ R ∧ P x ∈ R)
    (hout : ∀ j, j ∉ R → N' j = N j ∧ P' j = P j)
    (hin : ∀ x, x ∈ R → N' x ∈ R ∧ P' x ∈ R ∧ P' (N' x) = x ∧ N' (P' x) = x)
    (hlt : ∀ x, x ∈ R → x < n) : WF n N' P' where
  nlt := fun j hj => by
    by_cases hm : j ∈ R
    · exact hlt _ (hin j hm).1
    · rw [(hout j hm).1]
      exact h.nlt j hj
  plt := fun j hj => by
    by_cases hm : j ∈ R
    · exact hlt _ (hin j hm).2.1
    · rw [(hout j hm).2]
      exact h.plt j hj
  pn := fun j hj => by
    by_cases hm : j ∈ R
    · exact (hin j hm).2.2.1
    · have hm' : N j ∉ R := by
        intro hx
        have := (hc _ hx).2
        rw [h.pn j hj] at this
        exact hm this
      rw [(hout j hm).1, (hout _ hm').2]
      exact h.pn j hj
  np := fun j hj => by
    by_cases hm : j ∈ R
    · exact (hin j hm).2.2.2
    · have hm' : P j ∉ R := by
        intro hx
        have := (hc _ hx).1
        rw [h.np j hj] at this
        exact hm this
      rw [(hout j hm).2, (hout _ hm').1]
      exact h.np j hj

/-- **`list_merge` on a ring structure.** The result is a ring structure,
`dst` denotes the stable merge of the two sequences, `src` is empty, and
every list with a sentinel outside the two lists denotes what it did. -/
theorem list_merge_refines {links : Array Link} (h : Ring links) (keys : Array UInt64)
    {dst src : UInt32} {as bs : List Nat} (hdl : dst.toNat < links.size)
    (hsl : src.toNat < links.size) (hd : ListAt links dst.toNat as)
    (hs : ListAt links src.toNat bs) (hdisj : ∀ x, x ∈ dst.toNat :: as → x ∉ src.toNat :: bs)
    (fuel : Nat) (hf : as.length + bs.length < fuel) :
    ∃ out, list_merge links keys dst src fuel = some ((), out) ∧ Ring out ∧
      ListAt out dst.toNat (merge (keyOf keys) as bs) ∧ ListAt out src.toNat [] ∧
      ∀ t zs, ListAt links t zs → t ∉ dst.toNat :: as ++ src.toNat :: bs → ListAt out t zs := by
  have hvd := validAt_of_ring h hdl hd
  have hvs := validAt_of_ring h hsl hs
  obtain ⟨out, e, hv, hv', hsize, hframe⟩ := list_merge_spec keys hvd hvs hdisj fuel hf
  -- The hooks of the two lists are closed under the old links.
  have hclosed : ∀ x, x ∈ dst.toNat :: as ++ src.toNat :: bs →
      nextOf links x ∈ dst.toNat :: as ++ src.toNat :: bs ∧
      prevOf links x ∈ dst.toNat :: as ++ src.toNat :: bs := by
    intro x hx
    rcases List.mem_append.mp hx with e | e
    · exact ⟨List.mem_append_left _ (hd.next_mem e),
        List.mem_append_left _ (hd.prev_mem hvd.prev_next e).1⟩
    · exact ⟨List.mem_append_right _ (hs.next_mem e),
        List.mem_append_right _ (hs.prev_mem hvs.prev_next e).1⟩
  have hmem : ∀ x, x ∈ dst.toNat :: merge (keyOf keys) as bs →
      x ∈ dst.toNat :: as ++ src.toNat :: bs := by
    intro x hx
    rcases List.mem_cons.mp hx with e | e
    · simp [e]
    · rcases (mem_merge (keyOf keys) x as bs).mp e with e | e
      · exact List.mem_append_left _ (List.mem_cons_of_mem _ e)
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ e)
  have hsplit : ∀ x, x ∈ dst.toNat :: as ++ src.toNat :: bs →
      x ∈ dst.toNat :: merge (keyOf keys) as bs ∨ x = src.toNat := by
    intro x hx
    rcases List.mem_append.mp hx with e | e
    · rcases List.mem_cons.mp e with e | e
      · exact Or.inl (by simp [e])
      · exact Or.inl (List.mem_cons_of_mem _ ((mem_merge (keyOf keys) x as bs).mpr (Or.inl e)))
    · rcases List.mem_cons.mp e with e | e
      · exact Or.inr e
      · exact Or.inl (List.mem_cons_of_mem _ ((mem_merge (keyOf keys) x as bs).mpr (Or.inr e)))
  have hns : nextOf out src.toNat = src.toNat := hv'.list.close
  have hps : prevOf out src.toNat = src.toNat := by
    have := hv'.prev_next src.toNat (by simp)
    rw [hns] at this
    exact this
  have hsm : src.toNat ∈ dst.toNat :: as ++ src.toNat :: bs := by simp
  have hN : ∀ j, j ∉ dst.toNat :: as ++ src.toNat :: bs → nextOf out j = nextOf links j := by
    intro j hj
    unfold nextOf
    rw [hframe j hj]
  have hP : ∀ j, j ∉ dst.toNat :: as ++ src.toNat :: bs → prevOf out j = prevOf links j := by
    intro j hj
    unfold prevOf
    rw [hframe j hj]
  refine ⟨out, e, ⟨by rw [hsize]; exact h.size_lt, ?_⟩, hv.list, hv'.list, fun t zs ht hne => ?_⟩
  · rw [hsize]
    refine wf_local h.wf hclosed (fun j hj => ⟨hN j hj, hP j hj⟩) (fun x hx => ?_) (fun x hx => ?_)
    · rcases hsplit x hx with e | e
      · have hpm := hv.list.prev_mem hv.prev_next e
        exact ⟨hmem _ (hv.list.next_mem e), hmem _ hpm.1, hv.prev_next x e, hpm.2⟩
      · subst e
        rw [hns, hps]
        exact ⟨hsm, hsm, rfl, hns⟩
    · rcases List.mem_append.mp hx with e | e
      · exact ListAt.lt h hd hdl x e
      · exact ListAt.lt h hs hsl x e
  · refine isList_frame (fun x hx => ?_) ht
    exact hN x (fun hm => hne (ht.sentinel_mem (fun y hy => (hclosed y hy).1) hx hm))

/-! ## The two lists must be different: needed and not checked -/

/-- Merging the list with sentinel 0 and sequence 1, 2, 3 into itself:
the call returns without a trap, the sentinel is left as an empty list,
and the three former elements still link to each other and to the
sentinel (hook 3 has the sentinel as its successor, which has hook 0 as
its own). Evaluated by the kernel. -/
theorem merge_self_empties :
    list_merge #[⟨1, 3⟩, ⟨2, 0⟩, ⟨3, 1⟩, ⟨0, 2⟩] #[0, 0, 0, 0] 0 0 10 =
      some ((), #[⟨0, 0⟩, ⟨2, 3⟩, ⟨3, 1⟩, ⟨0, 2⟩]) := by
  decide

end Oak.Stdlib.Intrusive.ListMerge
