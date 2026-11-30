import Oak.Stdlib.IntrusiveListLaws

/-!
# Oak.Stdlib.IntrusiveListRange — `list_splice_range` on the extraction

`list_splice_range links pos first last` (stdlib/intrusive_list.oak) moves
the run `first..last` of one list to directly before `pos` with six stores
and no branch. This file proves, for every hook array that is a ring
structure (`Ring`), what the call does to the sequences (`ListAt`):

- `list_splice_range_other`: the run is a segment of the list `src` and
  `pos` is a position of a disjoint list `dst`: `src` loses the segment
  and `dst` gains it, in order, at that position.
- `list_splice_range_same`: `pos` is a position of the same list outside
  the run: the list is its old sequence with the segment moved to that
  position. `pos` directly after the run is allowed and changes nothing.
- `ring_splice_range`: the result is a ring structure.
- `list_splice_range_frame`: a list that holds none of `first`, `last`
  and `pos` denotes what it did.

The abstract side: removing a run is repeated removal of one hook
(`isList_remove_run`), inserting a chain is splicing from a list with a
fresh sentinel (`isList_insert_run`), and the links afterwards are the
ring composed with one 3-cycle (`wf_splice_range`).
-/

namespace Oak.Stdlib.IntrusiveRing

/-- Some index is above every member of a list. -/
theorem exists_above (l : List Nat) : ∃ m, ∀ x, x ∈ l → x < m := by
  induction l with
  | nil => exact ⟨0, fun x hx => by cases hx⟩
  | cons a l ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨m + a + 1, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with e | e
    · omega
    · have := hm x e
      omega

/-- Removal of a run: bypassing the segment `y, ys` of a list removes it
from the sequence. Only the links of the hooks that stay matter. -/
theorem isList_remove_run {N1 : Nat → Nat} {s : Nat} {l1 l2 : List Nat} :
    ∀ (ys : List Nat) (y : Nat) (N : Nat → Nat), IsList N s (l1 ++ y :: (ys ++ l2)) →
    N1 (lastOf s l1) = N (lastOf y ys) →
    (∀ j, j ∈ s :: (l1 ++ l2) → j ≠ lastOf s l1 → N1 j = N j) → IsList N1 s (l1 ++ l2) := by
  have hmem : lastOf s l1 ∈ s :: (l1 ++ l2) := by
    rcases List.mem_cons.mp (lastOf_mem_cons s l1) with e | e
    · simp [e]
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ e)
  intro ys
  induction ys with
  | nil =>
    intro y N h hpos hother
    have h' : IsList N s (l1 ++ y :: l2) := by simpa using h
    have hrem : IsList (fun j => if j ∈ s :: (l1 ++ l2) then N1 j else N j) s (l1 ++ l2) := by
      refine isList_remove h' ?_ (fun j _ hj2 => ?_)
      · show (if lastOf s l1 ∈ s :: (l1 ++ l2) then N1 (lastOf s l1) else N (lastOf s l1)) = N y
        rw [if_pos hmem]
        exact hpos
      · show (if j ∈ s :: (l1 ++ l2) then N1 j else N j) = N j
        split
        · rename_i hj
          exact hother j hj hj2
        · rfl
    refine isList_frame (fun x hx => ?_) hrem
    show N1 x = if x ∈ s :: (l1 ++ l2) then N1 x else N x
    rw [if_pos hx]
  | cons z ys ih =>
    intro y N h hpos hother
    have hnd : (s :: l1 ++ y :: z :: (ys ++ l2)).Nodup := h.nodup_cons
    have hne : lastOf z ys ≠ lastOf s l1 := by
      intro e
      refine (List.nodup_append.mp hnd).2.2 _ (lastOf_mem_cons s l1) (lastOf z ys) ?_ e.symm
      refine List.mem_cons_of_mem _ ?_
      rcases List.mem_cons.mp (lastOf_mem_cons z ys) with e | e
      · simp [e]
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ e)
    have hrem : IsList (fun j => if j = lastOf s l1 then N y else N j) s (l1 ++ z :: (ys ++ l2)) := by
      refine isList_remove (i := y) h ?_ (fun j _ hj2 => ?_)
      · show (if lastOf s l1 = lastOf s l1 then N y else N (lastOf s l1)) = N y
        rw [if_pos rfl]
      · show (if j = lastOf s l1 then N y else N j) = N j
        rw [if_neg hj2]
    refine ih z _ hrem ?_ (fun j hj hj2 => ?_)
    · show N1 (lastOf s l1) = if lastOf z ys = lastOf s l1 then N y else N (lastOf z ys)
      rw [if_neg hne]
      exact hpos
    · show N1 j = if j = lastOf s l1 then N y else N j
      rw [if_neg hj2]
      exact hother j hj hj2

/-- Insertion of a chain: linking the chain `y, ys`, disjoint from the
list, at a split point inserts its hooks there in order. -/
theorem isList_insert_run {N N' : Nat → Nat} {t y : Nat} {ys d1 d2 : List Nat}
    (hdst : IsList N t (d1 ++ d2)) (hch : Chain N y ys) (hnd : (y :: ys).Nodup)
    (hdisj : ∀ x, x ∈ y :: ys → x ∉ t :: (d1 ++ d2))
    (hN : ∀ j, N' j = if j = lastOf y ys then N (lastOf t d1) else if j = lastOf t d1 then y
      else N j) :
    IsList N' t (d1 ++ (y :: ys) ++ d2) := by
  obtain ⟨src, hsrc⟩ := exists_above ((y :: ys) ++ t :: (d1 ++ d2))
  have hs1 : src ∉ y :: ys := fun hm => Nat.lt_irrefl _ (hsrc src (List.mem_append_left _ hm))
  have hs2 : src ∉ t :: (d1 ++ d2) := fun hm => Nat.lt_irrefl _ (hsrc src (List.mem_append_right _ hm))
  have hlast : lastOf y ys ∈ y :: ys := lastOf_mem_cons y ys
  have hls : lastOf y ys ≠ src := fun e => hs1 (e ▸ hlast)
  have hbmem : lastOf t d1 ∈ t :: (d1 ++ d2) := by
    rcases List.mem_cons.mp (lastOf_mem_cons t d1) with e | e
    · simp [e]
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ e)
  have hbs : lastOf t d1 ≠ src := fun e => hs2 (e ▸ hbmem)
  have hbl : lastOf t d1 ≠ lastOf y ys := fun e => hdisj _ hlast (e ▸ hbmem)
  -- Close the chain through the fresh sentinel `src`.
  let N0 : Nat → Nat := fun j => if j = src then y else if j = lastOf y ys then src else N j
  have hN0 : ∀ j, N0 j = if j = src then y else if j = lastOf y ys then src else N j := fun _ => rfl
  have hsl : IsList N0 src (y :: ys) := by
    refine ⟨⟨by rw [hN0, if_pos rfl], ?_⟩, ?_, hs1, hnd⟩
    · refine chain_congr hnd (fun x hx hne => ?_) hch
      have hxs : x ≠ src := fun e => hs1 (e ▸ hx)
      rw [hN0, if_neg hxs, if_neg hne]
    · show N0 (lastOf y ys) = src
      rw [hN0, if_neg hls, if_pos rfl]
  have hdl : IsList N0 t (d1 ++ d2) := by
    refine isList_frame (fun x hx => ?_) hdst
    have hxs : x ≠ src := fun e => hs2 (e ▸ hx)
    have hxl : x ≠ lastOf y ys := fun e => hdisj _ hlast (e ▸ hx)
    rw [hN0, if_neg hxs, if_neg hxl]
  have hd' : ∀ x, x ∈ src :: y :: ys → x ∉ t :: (d1 ++ d2) := by
    intro x hx
    rcases List.mem_cons.mp hx with e | e
    · exact e ▸ hs2
    · exact hdisj x e
  have hres := (isList_splice (N' := fun j => if j = src then src else if j = lastOf y ys then
      N0 (lastOf t d1) else if j = lastOf t d1 then y else N0 j) hsl hdl hd' (fun _ => rfl)).1
  refine isList_frame (fun x hx => ?_) hres
  have hxs : x ≠ src := by
    intro e
    subst e
    rcases List.mem_cons.mp hx with e | e
    · exact hs2 (by simp [e])
    · rcases List.mem_append.mp e with e | e
      · rcases List.mem_append.mp e with e | e
        · exact hs2 (List.mem_cons_of_mem _ (List.mem_append_left _ e))
        · exact hs1 e
      · exact hs2 (List.mem_cons_of_mem _ (List.mem_append_right _ e))
  show N' x = if x = src then src else if x = lastOf y ys then N0 (lastOf t d1)
    else if x = lastOf t d1 then y else N0 x
  rw [hN, if_neg hxs, hN0 (lastOf t d1), if_neg hbs, if_neg hbl, hN0 x, if_neg hxs]
  by_cases h1 : x = lastOf y ys
  · rw [if_pos h1, if_pos h1]
  · rw [if_neg h1, if_neg h1, if_neg h1]

/-- Moving a run within a ring structure keeps it one: the links are the
old ones composed with the 3-cycle of the hook before the run, the last
hook of the run and the hook before the insertion point. -/
theorem wf_splice_range {n : Nat} {N P N' P' : Nat → Nat} (h : WF n N P) {pos first last : Nat}
    (hpos : pos < n) (hfirst : first < n) (hlast : last < n)
    (h1 : P first ≠ last) (h2 : pos ≠ first) (h3 : pos ≠ N last)
    (hN : ∀ j, N' j = if j = last then pos else if j = P pos then first
      else if j = P first then N last else N j)
    (hP : ∀ j, P' j = if j = pos then last else if j = first then P pos
      else if j = N last then P first else P j) : WF n N' P' := by
  have hl : P first < n := h.plt first hfirst
  have hb : P pos < n := h.plt pos hpos
  have hnl : N (P first) = first := h.np first hfirst
  have hnb : N (P pos) = pos := h.np pos hpos
  have hpn : P (N last) = last := h.pn last hlast
  have hbl : P pos ≠ P first := fun e => h2 (h.p_inj hpos hfirst e)
  have hba : P pos ≠ last := by
    intro e
    apply h3
    rw [← e, hnb]
  have w1 := wf_swap h hl hb
  have w2 := wf_swap w1 hl hlast
  refine w2.congr (fun j hj => ?_) (fun j hj => ?_)
  · rw [hN]
    show _ = N (swap (P first) (P pos) (swap (P first) last j))
    unfold swap
    by_cases c1 : j = last
    · subst c1
      ring_cases
    · by_cases c2 : j = P pos
      · subst c2
        ring_cases
      · by_cases c3 : j = P first
        · subst c3
          ring_cases
        · ring_cases
  · rw [hP]
    show _ = swap (P first) last (swap (P first) (P pos) (P j))
    unfold swap
    by_cases c1 : j = pos
    · subst c1
      ring_cases
    · by_cases c2 : j = first
      · subst c2
        ring_cases
      · by_cases c3 : j = N last
        · subst c3
          ring_cases
        · have d1 : P j ≠ P pos := fun e => c1 (h.p_inj hj hpos e)
          have d2 : P j ≠ P first := fun e => c2 (h.p_inj hj hfirst e)
          have d3 : P j ≠ last := by
            intro e
            apply c3
            have := h.np j hj
            rw [e] at this
            exact this.symm
          ring_cases

end Oak.Stdlib.IntrusiveRing

namespace Oak.Stdlib.Intrusive

open Oak.Stdlib.IntrusiveRing

/-- The first two stores of `list_splice_range`: the run is bypassed. -/
def cutArr (links : Array Link) (first last : UInt32) : Array Link :=
  let left : UInt32 := (links.getD first.toNat default).prev
  let right : UInt32 := (links.getD last.toNat default).next
  let l1 := links.setIfInBounds left.toNat { (links.getD left.toNat default) with next := right }
  l1.setIfInBounds right.toNat { (l1.getD right.toNat default) with prev := left }

/-- The last four stores of `list_splice_range`: the run is linked before
`pos`. -/
def linkArr (c : Array Link) (pos first last : UInt32) : Array Link :=
  let before : UInt32 := (c.getD pos.toNat default).prev
  let l3 := c.setIfInBounds before.toNat { (c.getD before.toNat default) with next := first }
  let l4 := l3.setIfInBounds first.toNat { (l3.getD first.toNat default) with prev := before }
  let l5 := l4.setIfInBounds last.toNat { (l4.getD last.toNat default) with next := pos }
  l5.setIfInBounds pos.toNat { (l5.getD pos.toNat default) with prev := last }

/-- The array `list_splice_range` returns. -/
def spliceRangeArr (links : Array Link) (pos first last : UInt32) : Array Link :=
  linkArr (cutArr links first last) pos first last

theorem list_splice_range_eq (links : Array Link) (pos first last : UInt32) (fuel : Nat) :
    list_splice_range links pos first last fuel = some ((), spliceRangeArr links pos first last) :=
  rfl

@[simp] theorem cutArr_size (links : Array Link) (first last : UInt32) :
    (cutArr links first last).size = links.size := by
  simp [cutArr]

@[simp] theorem linkArr_size (c : Array Link) (pos first last : UInt32) :
    (linkArr c pos first last).size = c.size := by
  simp [linkArr]

@[simp] theorem spliceRangeArr_size (links : Array Link) (pos first last : UInt32) :
    (spliceRangeArr links pos first last).size = links.size := by
  simp [spliceRangeArr]

theorem nextOf_cutArr {links : Array Link} {first last : UInt32}
    (h1 : prevOf links first.toNat < links.size) (j : Nat) :
    nextOf (cutArr links first last) j =
      if j = prevOf links first.toNat then nextOf links last.toNat else nextOf links j := by
  simp only [cutArr, nextOf_set, getD_next, getD_prev, Array.size_setIfInBounds]
  by_cases c0 : j = prevOf links first.toNat
  · subst c0
    ring_cases
  · by_cases c1 : j = nextOf links last.toNat
    · subst c1
      ring_cases
    · ring_cases

theorem prevOf_cutArr {links : Array Link} {first last : UInt32}
    (h2 : nextOf links last.toNat < links.size) (j : Nat) :
    prevOf (cutArr links first last) j =
      if j = nextOf links last.toNat then prevOf links first.toNat else prevOf links j := by
  simp only [cutArr, prevOf_set, getD_next, getD_prev, Array.size_setIfInBounds]
  by_cases c0 : j = nextOf links last.toNat
  · subst c0
    ring_cases
  · by_cases c1 : j = prevOf links first.toNat
    · subst c1
      ring_cases
    · ring_cases

theorem nextOf_linkArr {c : Array Link} {pos first last : UInt32}
    (h1 : prevOf c pos.toNat < c.size) (h2 : last.toNat < c.size) (j : Nat) :
    nextOf (linkArr c pos first last) j =
      if j = last.toNat then pos.toNat else if j = prevOf c pos.toNat then first.toNat
      else nextOf c j := by
  simp only [linkArr, nextOf_set, getD_next, getD_prev, Array.size_setIfInBounds]
  by_cases c0 : j = last.toNat
  · subst c0
    ring_cases
  · by_cases c1 : j = prevOf c pos.toNat
    · subst c1
      ring_cases
    · by_cases c2 : j = first.toNat
      · subst c2
        ring_cases
      · by_cases c3 : j = pos.toNat
        · subst c3
          ring_cases
        · ring_cases

theorem prevOf_linkArr {c : Array Link} {pos first last : UInt32}
    (h1 : pos.toNat < c.size) (h2 : first.toNat < c.size) (j : Nat) :
    prevOf (linkArr c pos first last) j =
      if j = pos.toNat then last.toNat else if j = first.toNat then prevOf c pos.toNat
      else prevOf c j := by
  simp only [linkArr, prevOf_set, getD_prev, Array.size_setIfInBounds]
  by_cases c0 : j = pos.toNat
  · subst c0
    ring_cases
  · by_cases c1 : j = first.toNat
    · subst c1
      ring_cases
    · by_cases c2 : j = prevOf c pos.toNat
      · subst c2
        ring_cases
      · by_cases c3 : j = last.toNat
        · subst c3
          ring_cases
        · ring_cases

/-- The hook the run is linked after: the predecessor of `pos` once the run
is bypassed. -/
def beforeOf (links : Array Link) (pos first last : UInt32) : Nat :=
  if pos.toNat = nextOf links last.toNat then prevOf links first.toNat else prevOf links pos.toNat

theorem nextOf_spliceRangeArr {links : Array Link} (h : Ring links) {pos first last : UInt32}
    (hpos : pos.toNat < links.size) (hfirst : first.toNat < links.size)
    (hlast : last.toNat < links.size) (j : Nat) :
    nextOf (spliceRangeArr links pos first last) j =
      if j = last.toNat then pos.toNat else if j = beforeOf links pos first last then first.toNat
      else if j = prevOf links first.toNat then nextOf links last.toNat else nextOf links j := by
  have h1 := h.prev_lt hfirst
  have h2 := h.next_lt hlast
  have h3 := h.prev_lt hpos
  have hb : prevOf (cutArr links first last) pos.toNat = beforeOf links pos first last :=
    prevOf_cutArr h2 _
  have hblt : beforeOf links pos first last < links.size := by
    unfold beforeOf
    split
    · exact h1
    · exact h3
  unfold spliceRangeArr
  rw [nextOf_linkArr (by rw [hb, cutArr_size]; exact hblt) (by rw [cutArr_size]; exact hlast),
    hb, nextOf_cutArr h1]

theorem prevOf_spliceRangeArr {links : Array Link} (h : Ring links) {pos first last : UInt32}
    (hpos : pos.toNat < links.size) (hfirst : first.toNat < links.size)
    (hlast : last.toNat < links.size) (j : Nat) :
    prevOf (spliceRangeArr links pos first last) j =
      if j = pos.toNat then last.toNat else if j = first.toNat then beforeOf links pos first last
      else if j = nextOf links last.toNat then prevOf links first.toNat else prevOf links j := by
  have h2 := h.next_lt hlast
  have hb : prevOf (cutArr links first last) pos.toNat = beforeOf links pos first last :=
    prevOf_cutArr h2 _
  unfold spliceRangeArr
  rw [prevOf_linkArr (by rw [cutArr_size]; exact hpos) (by rw [cutArr_size]; exact hfirst),
    hb, prevOf_cutArr h2]

/-- `list_splice_range` keeps the ring structure: `first` and `last` bound
a run that is not a whole ring, and `pos` is not its first hook. -/
theorem ring_splice_range {links : Array Link} (h : Ring links) {pos first last : UInt32}
    (hpos : pos.toNat < links.size) (hfirst : first.toNat < links.size)
    (hlast : last.toNat < links.size) (h1 : prevOf links first.toNat ≠ last.toNat)
    (h2 : pos.toNat ≠ first.toNat) : Ring (spliceRangeArr links pos first last) where
  size_lt := by rw [spliceRangeArr_size]; exact h.size_lt
  wf := by
    rw [spliceRangeArr_size]
    by_cases c : pos.toNat = nextOf links last.toNat
    · -- `pos` directly after the run: every store writes the value already there.
      have hnl : nextOf links (prevOf links first.toNat) = first.toNat := h.wf.np _ hfirst
      have hpn : prevOf links (nextOf links last.toNat) = last.toNat := h.wf.pn _ hlast
      refine h.wf.congr (fun j _ => ?_) (fun j _ => ?_)
      · rw [nextOf_spliceRangeArr h hpos hfirst hlast, beforeOf, if_pos c]
        by_cases c1 : j = last.toNat
        · rw [if_pos c1, c1, c]
        · rw [if_neg c1]
          by_cases c2 : j = prevOf links first.toNat
          · rw [if_pos c2, c2, hnl]
          · rw [if_neg c2, if_neg c2]
      · rw [prevOf_spliceRangeArr h hpos hfirst hlast, beforeOf, if_pos c]
        by_cases c1 : j = pos.toNat
        · rw [if_pos c1, c1, c, hpn]
        · rw [if_neg c1]
          by_cases c2 : j = first.toNat
          · rw [if_pos c2, c2]
          · rw [if_neg c2, if_neg (c ▸ c1)]
    · refine wf_splice_range h.wf hpos hfirst hlast h1 h2 c (fun j => ?_) (fun j => ?_)
      · rw [nextOf_spliceRangeArr h hpos hfirst hlast, beforeOf, if_neg c]
      · rw [prevOf_spliceRangeArr h hpos hfirst hlast, beforeOf, if_neg c]

/-- The `next` links once the run that ends at `last` is bypassed from the
hook `b` before it. -/
def cutNext (links : Array Link) (b : Nat) (last : UInt32) (j : Nat) : Nat :=
  if j = b then nextOf links last.toNat else nextOf links j

/-- The facts about a run `first, ys` of the list `s` that the theorems
below share. -/
theorem run_facts {links : Array Link} (h : Ring links) {first last : UInt32} {s : Nat}
    {l1 ys l2 : List Nat} (hs : s < links.size)
    (hl : ListAt links s (l1 ++ first.toNat :: (ys ++ l2)))
    (hlast : lastOf first.toNat ys = last.toNat) :
    first.toNat < links.size ∧ last.toNat < links.size ∧
      prevOf links first.toNat = lastOf s l1 ∧
      (∀ x, x ∈ first.toNat :: ys → x ∉ s :: (l1 ++ l2)) ∧ (first.toNat :: ys).Nodup ∧
      IsList (cutNext links (lastOf s l1) last) s (l1 ++ l2) ∧
      Chain (cutNext links (lastOf s l1) last) first.toNat ys := by
  have hlt := hl.lt h hs
  have hsub : ∀ x, x ∈ first.toNat :: ys → x ∈ s :: (l1 ++ first.toNat :: (ys ++ l2)) := by
    intro x hx
    refine List.mem_cons_of_mem _ (List.mem_append_right _ ?_)
    rcases List.mem_cons.mp hx with e | e
    · simp [e]
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ e)
  have hbmem : lastOf s l1 ∈ s :: l1 := lastOf_mem_cons s l1
  have hblt : lastOf s l1 < links.size := by
    apply hlt
    rcases List.mem_cons.mp hbmem with e | e
    · simp [e]
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ e)
  have hnd : (s :: l1 ++ first.toNat :: (ys ++ l2)).Nodup := hl.nodup_cons
  have hnd2 : ((s :: l1) ++ ((first.toNat :: ys) ++ l2)).Nodup := by simpa using hnd
  have hx := List.nodup_append.mp hnd2
  have hy := List.nodup_append.mp hx.2.1
  have hdisj : ∀ x, x ∈ first.toNat :: ys → x ∉ s :: (l1 ++ l2) := by
    intro x hxr hm
    have hm' : x ∈ (s :: l1) ++ l2 := by simpa using hm
    rcases List.mem_append.mp hm' with e | e
    · exact hx.2.2 x e x (List.mem_append_left _ hxr) rfl
    · exact hy.2.2 x hxr x e rfl
  have hne : ∀ x, x ∈ first.toNat :: ys → x ≠ lastOf s l1 := by
    intro x hxr e
    exact hx.2.2 _ hbmem x (List.mem_append_left _ hxr) e.symm
  have hch : Chain (nextOf links) first.toNat ys := by
    have h1 := ((chain_append (nextOf links) s l1 (first.toNat :: (ys ++ l2))).mp hl.chain).2.2
    exact ((chain_append (nextOf links) first.toNat ys l2).mp h1).1
  refine ⟨hlt _ (hsub _ (by simp)), ?_, IsList.prev_at_split h.wf hl hblt, hdisj, hy.1, ?_, ?_⟩
  · rw [← hlast]
    exact hlt _ (hsub _ (lastOf_mem_cons _ _))
  · refine isList_remove_run ys first.toNat (nextOf links) hl ?_ (fun j _ hj => ?_)
    · rw [cutNext, if_pos rfl, hlast]
    · rw [cutNext, if_neg hj]
  · refine chain_congr_all (fun x hxr => ?_) hch
    rw [cutNext, if_neg (hne x hxr)]

/-- Linking the bypassed run before `pos`, for a list `t` of the bypassed
structure whose split point `d1 | d2` is at `pos`. -/
theorem splice_range_core {links : Array Link} (h : Ring links) {pos first last : UInt32}
    {s t : Nat} {l1 ys l2 d1 d2 : List Nat} (hs : s < links.size)
    (hl : ListAt links s (l1 ++ first.toNat :: (ys ++ l2)))
    (hlast : lastOf first.toNat ys = last.toNat)
    (ht : IsList (cutNext links (lastOf s l1) last) t (d1 ++ d2))
    (hpos : cutNext links (lastOf s l1) last (lastOf t d1) = pos.toNat)
    (hblt : lastOf t d1 < links.size)
    (hdisj : ∀ x, x ∈ first.toNat :: ys → x ∉ t :: (d1 ++ d2)) :
    Ring (spliceRangeArr links pos first last) ∧
      ListAt (spliceRangeArr links pos first last) t (d1 ++ (first.toNat :: ys) ++ d2) ∧
      ∀ x, x ≠ last.toNat → x ≠ lastOf t d1 →
        nextOf (spliceRangeArr links pos first last) x = cutNext links (lastOf s l1) last x := by
  obtain ⟨hfirst, hlastlt, hL, hrun, hnd, _, hch⟩ := run_facts h hs hl hlast
  have hbmem : lastOf t d1 ∈ t :: (d1 ++ d2) := by
    rcases List.mem_cons.mp (lastOf_mem_cons t d1) with e | e
    · simp [e]
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ e)
  have hlastmem : last.toNat ∈ first.toNat :: ys := hlast ▸ lastOf_mem_cons _ _
  have hposmem : pos.toNat ∈ t :: (d1 ++ d2) := hpos ▸ ht.next_mem hbmem
  have hposlt : pos.toNat < links.size := by
    rw [← hpos, cutNext]
    split
    · exact h.next_lt hlastlt
    · exact h.next_lt hblt
  have hB : beforeOf links pos first last = lastOf t d1 := by
    unfold beforeOf
    by_cases c : lastOf t d1 = lastOf s l1
    · rw [cutNext, if_pos c] at hpos
      rw [if_pos hpos.symm, hL, c]
    · rw [cutNext, if_neg c] at hpos
      have hne : pos.toNat ≠ nextOf links last.toNat := by
        intro e
        have := h.wf.n_inj hblt hlastlt (hpos.trans e)
        exact hdisj _ hlastmem (this ▸ hbmem)
      rw [if_neg hne, ← hpos]
      exact h.wf.pn _ hblt
  have hN : ∀ j, nextOf (spliceRangeArr links pos first last) j =
      if j = last.toNat then pos.toNat else if j = lastOf t d1 then first.toNat
      else cutNext links (lastOf s l1) last j := by
    intro j
    rw [nextOf_spliceRangeArr h hposlt hfirst hlastlt, hB, hL]
    rfl
  refine ⟨ring_splice_range h hposlt hfirst hlastlt ?_ ?_, ?_, fun x h1 h2 => ?_⟩
  · rw [hL]
    intro e
    exact hrun _ hlastmem (by
      rw [← e]
      rcases List.mem_cons.mp (lastOf_mem_cons s l1) with e | e
      · simp [e]
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ e))
  · intro e
    exact hdisj _ (by simp) (e ▸ hposmem)
  · refine isList_insert_run ht hch hnd hdisj (fun j => ?_)
    rw [hN, hlast, hpos]
  · rw [hN, if_neg h1, if_neg h2]

/-- **`list_splice_range` within one list.** On a ring structure, for the
list with sentinel `s` denoting `l1 ++ first :: ys ++ l2` where the run
`first :: ys` ends at `last`, and `pos` the hook at a split point
`m1 | m2` of the rest of the list (`m2`'s first hook, or the sentinel when
`m2` is empty): the result is a ring structure in which the list denotes
`m1 ++ first :: ys ++ m2`. -/
theorem list_splice_range_same {links : Array Link} (h : Ring links) {pos first last : UInt32}
    {s : Nat} {l1 ys l2 m1 m2 : List Nat} (hs : s < links.size)
    (hl : ListAt links s (l1 ++ first.toNat :: (ys ++ l2)))
    (hlast : lastOf first.toNat ys = last.toNat) (hm : l1 ++ l2 = m1 ++ m2)
    (hpos : (m2 ++ [s]).head? = some pos.toNat) (fuel : Nat) :
    list_splice_range links pos first last fuel = some ((), spliceRangeArr links pos first last) ∧
      Ring (spliceRangeArr links pos first last) ∧
      ListAt (spliceRangeArr links pos first last) s (m1 ++ (first.toNat :: ys) ++ m2) := by
  obtain ⟨_, _, _, hrun, _, hcut, _⟩ := run_facts h hs hl hlast
  rw [hm] at hcut hrun
  have hp : cutNext links (lastOf s l1) last (lastOf s m1) = pos.toNat := by
    have h1 := hcut.next_at_split
    rw [List.head?_eq_some_head (by simp)] at hpos
    rw [h1]
    exact Option.some.inj hpos
  have hblt : lastOf s m1 < links.size := by
    apply hl.lt h hs
    have hmem : lastOf s m1 ∈ s :: (l1 ++ l2) := by
      rw [hm]
      rcases List.mem_cons.mp (lastOf_mem_cons s m1) with e | e
      · simp [e]
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ e)
    rcases List.mem_cons.mp hmem with e | e
    · simp [e]
    · refine List.mem_cons_of_mem _ ?_
      rcases List.mem_append.mp e with e | e
      · exact List.mem_append_left _ e
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ e))
  obtain ⟨hr, hres, _⟩ := splice_range_core h hs hl hlast hcut hp hblt hrun
  exact ⟨rfl, hr, hres⟩

/-- **`list_splice_range` between two lists.** On a ring structure, for
the list `src` denoting `l1 ++ first :: ys ++ l2` where the run
`first :: ys` ends at `last`, and `pos` the hook after the split point
`d1 | d2` of a disjoint list `dst`: the result is a ring structure in
which `src` denotes `l1 ++ l2` and `dst` denotes `d1 ++ first :: ys ++ d2`. -/
theorem list_splice_range_other {links : Array Link} (h : Ring links) {pos first last : UInt32}
    {src dst : Nat} {l1 ys l2 d1 d2 : List Nat} (hsrc : src < links.size) (hdst : dst < links.size)
    (hl : ListAt links src (l1 ++ first.toNat :: (ys ++ l2)))
    (hlast : lastOf first.toNat ys = last.toNat) (hd : ListAt links dst (d1 ++ d2))
    (hpos : nextOf links (lastOf dst d1) = pos.toNat)
    (hdisj : ∀ x, x ∈ src :: (l1 ++ first.toNat :: (ys ++ l2)) → x ∉ dst :: (d1 ++ d2))
    (fuel : Nat) :
    list_splice_range links pos first last fuel = some ((), spliceRangeArr links pos first last) ∧
      Ring (spliceRangeArr links pos first last) ∧
      ListAt (spliceRangeArr links pos first last) src (l1 ++ l2) ∧
      ListAt (spliceRangeArr links pos first last) dst (d1 ++ (first.toNat :: ys) ++ d2) := by
  obtain ⟨_, _, _, _, _, hcut, _⟩ := run_facts h hsrc hl hlast
  have hbsrc : lastOf src l1 ∈ src :: (l1 ++ first.toNat :: (ys ++ l2)) := by
    rcases List.mem_cons.mp (lastOf_mem_cons src l1) with e | e
    · simp [e]
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ e)
  have hbmem : lastOf dst d1 ∈ dst :: (d1 ++ d2) := by
    rcases List.mem_cons.mp (lastOf_mem_cons dst d1) with e | e
    · simp [e]
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ e)
  have hdne : ∀ x, x ∈ dst :: (d1 ++ d2) → x ≠ lastOf src l1 := fun x hx e =>
    hdisj _ hbsrc (e ▸ hx)
  have ht : IsList (cutNext links (lastOf src l1) last) dst (d1 ++ d2) := by
    refine isList_frame (fun x hx => ?_) hd
    rw [cutNext, if_neg (hdne x hx)]
  have hp : cutNext links (lastOf src l1) last (lastOf dst d1) = pos.toNat := by
    rw [cutNext, if_neg (hdne _ hbmem)]
    exact hpos
  have hrun : ∀ x, x ∈ first.toNat :: ys → x ∉ dst :: (d1 ++ d2) := by
    intro x hx
    apply hdisj
    refine List.mem_cons_of_mem _ (List.mem_append_right _ ?_)
    rcases List.mem_cons.mp hx with e | e
    · simp [e]
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ e)
  obtain ⟨hr, hres, hfr⟩ := splice_range_core h hsrc hl hlast ht hp (hd.lt h hdst _ hbmem) hrun
  refine ⟨rfl, hr, isList_frame (fun x hx => ?_) hcut, hres⟩
  have hxs : x ∈ src :: (l1 ++ first.toNat :: (ys ++ l2)) := by
    rcases List.mem_cons.mp hx with e | e
    · simp [e]
    · refine List.mem_cons_of_mem _ ?_
      rcases List.mem_append.mp e with e | e
      · exact List.mem_append_left _ e
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ e))
  refine hfr x ?_ (fun e => hdisj x hxs (e ▸ hbmem))
  intro e
  have hnd : (src :: l1 ++ first.toNat :: (ys ++ l2)).Nodup := hl.nodup_cons
  have hnd2 : ((src :: l1) ++ ((first.toNat :: ys) ++ l2)).Nodup := by simpa using hnd
  have hx1 := List.nodup_append.mp hnd2
  have hy := List.nodup_append.mp hx1.2.1
  have hlm : last.toNat ∈ first.toNat :: ys := hlast ▸ lastOf_mem_cons _ _
  have hx' : x ∈ (src :: l1) ++ l2 := by simpa using hx
  rcases List.mem_append.mp hx' with e1 | e1
  · exact hx1.2.2 x e1 _ (List.mem_append_left _ hlm) e
  · exact hy.2.2 _ hlm x e1 e.symm

/-- The frame of `list_splice_range`: a list that holds none of `first`,
`last` and `pos` denotes what it did. -/
theorem list_splice_range_frame {links : Array Link} (h : Ring links) {pos first last : UInt32}
    (hpos : pos.toNat < links.size) (hfirst : first.toNat < links.size)
    (hlast : last.toNat < links.size) {t : Nat} {zs : List Nat} (hl : ListAt links t zs)
    (h1 : first.toNat ∉ t :: zs) (h2 : last.toNat ∉ t :: zs) (h3 : pos.toNat ∉ t :: zs) :
    ListAt (spliceRangeArr links pos first last) t zs := by
  refine isList_frame (fun x hx => ?_) hl
  have hn := hl.next_mem hx
  have c1 : x ≠ last.toNat := fun e => h2 (e ▸ hx)
  have c3 : x ≠ prevOf links first.toNat := by
    intro e
    rw [e, h.wf.np _ hfirst] at hn
    exact h1 hn
  have c2 : x ≠ beforeOf links pos first last := by
    unfold beforeOf
    split
    · exact c3
    · intro e
      rw [e, h.wf.np _ hpos] at hn
      exact h3 hn
  rw [nextOf_spliceRangeArr h hpos hfirst hlast, if_neg c1, if_neg c2, if_neg c3]

/-! ## The precondition on `pos` is needed and not checked -/

/-- The list with sentinel 0 and sequence 1, 2, 3. -/
def witness : Array Link := #[⟨1, 3⟩, ⟨2, 0⟩, ⟨3, 1⟩, ⟨0, 2⟩]

/-- `pos` inside the run (`pos = 2`, the run 1..3): the call returns
without a trap, the list is left empty, hook 1 is linked to itself and
hooks 2 and 3 form a ring with no sentinel. Evaluated by the kernel. -/
theorem splice_range_pos_inside :
    list_splice_range witness 2 1 3 0 = some ((), #[⟨0, 0⟩, ⟨1, 1⟩, ⟨3, 3⟩, ⟨2, 2⟩]) := by
  decide

end Oak.Stdlib.Intrusive
