import Oak.Stdlib.IntrusiveListLaws
import Oak.Stdlib.IntrusiveHashWalk

/-!
# Oak.Stdlib.IntrusiveCounted — the counted list header keeps the length

Universal theorems about `counted_*` of `stdlib/intrusive_list.oak`, on
the extraction, over the ring model of `Oak.Stdlib.IntrusiveListLaws`.

`CList list links xs`: the header array has a slot, the hook array is a
`Ring`, the list at the header's sentinel denotes `xs` (`ListAt`), and the
header's count is the length of `xs`.

- `counted_size_spec`: the count is the length of the sequence.
- `counted_push_front_spec`, `counted_push_back_spec`: a hook in range,
  self-linked and not the sentinel is added at the front or the back, and
  the count follows. The increment does not wrap: the sentinel and the
  elements are distinct hooks of an array whose size fits `u32`
  (`CList.length_lt`).
- `counted_pop_front_spec`, `counted_pop_back_spec`: `NIL` and no change
  on the empty list; otherwise the first or last element is returned and
  removed, and the count follows.

- `counted_init_spec`: on a ring structure, an in-range unlinked hook
  becomes the sentinel of the empty counted list.
- `counted_insert_before_spec`, `counted_insert_after_spec`: insertion at
  a split point of the sequence, the position given as in
  `list_insert_before_refines` and `list_insert_after_refines`.
- `counted_erase_spec`: an element is removed and left unlinked.
- `counted_splice_spec`: the second list is appended to the first and
  emptied, and the two counts follow; the sum does not wrap, because the
  two sentinels and all elements are distinct hooks of one array.

The count is exact only for hooks of the list: `counted_erase` of a hook
that is not an element, and an insertion at a position of another list,
are outside these statements.
-/

namespace Oak.Stdlib.Intrusive.CountedList

open Oak.Stdlib.Intrusive
open Oak.Stdlib.IntrusiveRing
open Oak.Stdlib.Intrusive.Heap (length_le_of_nodup_subset add1 sub1)
open Oak.Stdlib.Intrusive.HashSet (NILn nil_iff)

/-- Sentinel and count of the header. -/
def Cs (list : Array Counted) : Nat := (list.getD 0 (default : Counted)).sentinel.toNat

def Cn (list : Array Counted) : Nat := (list.getD 0 (default : Counted)).size.toNat

theorem Cs_set {list : Array Counted} (hq : 0 < list.size) (v : UInt32) :
    Cs (list.setIfInBounds 0 { (list.getD 0 (default : Counted)) with size := v }) = Cs list := by
  unfold Cs
  rw [HashSet.getD_set _ _ _ _ hq]
  simp

theorem Cn_set {list : Array Counted} (hq : 0 < list.size) (v : UInt32) :
    Cn (list.setIfInBounds 0 { (list.getD 0 (default : Counted)) with size := v }) = v.toNat := by
  unfold Cn
  rw [HashSet.getD_set _ _ _ _ hq]
  simp

/-- The counted list holds the sequence `xs` and its count is the length. -/
structure CList (list : Array Counted) (links : Array Link) (xs : List Nat) : Prop where
  lpos : 0 < list.size
  ring : Ring links
  ssz : Cs list < links.size
  at_ : ListAt links (Cs list) xs
  count : Cn list = xs.length

/-- Pigeonhole: the sentinel and the elements are distinct hooks. -/
theorem CList.length_lt {list : Array Counted} {links : Array Link} {xs : List Nat}
    (h : CList list links xs) : xs.length + 1 ≤ links.size := by
  have nd := IsList.nodup_cons h.at_
  have := length_le_of_nodup_subset (A := Cs list :: xs) (B := List.range links.size) nd
    (fun a ha => List.mem_range.mpr (ListAt.lt h.ring h.at_ h.ssz a ha))
  simpa using this

/-- `counted_size` is the length of the sequence. -/
theorem counted_size_spec {list : Array Counted} {links : Array Link} {xs : List Nat}
    (h : CList list links xs) (fuel : Nat) :
    ∃ r, counted_size list fuel = some (r, list) ∧ r.toNat = xs.length :=
  ⟨_, rfl, h.count⟩

/-- `counted_push_front` of a hook that is in range, self-linked and not
the sentinel: the sequence gains it at the front and the count follows. -/
theorem counted_push_front_spec {list : Array Counted} {links : Array Link} {xs : List Nat}
    {i : UInt32} (h : CList list links xs) (hi : i.toNat < links.size)
    (hself : nextOf links i.toNat = i.toNat) (hne : i.toNat ≠ Cs list) (fuel : Nat) :
    ∃ list' links', counted_push_front list links i fuel = some ((), list', links') ∧
      CList list' links' (i.toNat :: xs) := by
  obtain ⟨e, r, l⟩ := list_insert_after_refines h.ring
    (pos := (list.getD 0 (default : Counted)).sentinel) (l1 := []) (l2 := xs) h.ssz hi h.at_ rfl
    hself hne fuel
  have hlen := h.length_lt
  have hsz := h.ring.size_lt
  have hcnt : (list.getD 0 (default : Counted)).size.toNat = xs.length := h.count
  have hc : ((list.getD 0 (default : Counted)).size + (1 : UInt32)).toNat = xs.length + 1 := by
    rw [add1 _ (by omega), hcnt]
  unfold counted_push_front
  simp only [e, bind, Option.bind]
  refine ⟨_, _, rfl, ⟨by simpa using h.lpos, r, ?_, ?_, ?_⟩⟩
  · rw [Cs_set h.lpos]
    simpa [insertAfterArr] using h.ssz
  · rw [Cs_set h.lpos]
    exact l
  · rw [Cn_set h.lpos, hc]
    rfl

/-- `counted_push_back` of a hook that is in range, self-linked and not
the sentinel: the sequence gains it at the back and the count follows. -/
theorem counted_push_back_spec {list : Array Counted} {links : Array Link} {xs : List Nat}
    {i : UInt32} (h : CList list links xs) (hi : i.toNat < links.size)
    (hself : nextOf links i.toNat = i.toNat) (hne : i.toNat ≠ Cs list) (fuel : Nat) :
    ∃ list' links', counted_push_back list links i fuel = some ((), list', links') ∧
      CList list' links' (xs ++ [i.toNat]) := by
  obtain ⟨e, r, l⟩ := list_insert_before_refines h.ring
    (pos := (list.getD 0 (default : Counted)).sentinel) (l1 := xs) (l2 := []) h.ssz hi
    (by rw [List.append_nil]; exact h.at_) (IsList.close h.at_) hself hne fuel
  have hlen := h.length_lt
  have hsz := h.ring.size_lt
  have hcnt : (list.getD 0 (default : Counted)).size.toNat = xs.length := h.count
  have hc : ((list.getD 0 (default : Counted)).size + (1 : UInt32)).toNat = xs.length + 1 := by
    rw [add1 _ (by omega), hcnt]
  unfold counted_push_back
  simp only [e, bind, Option.bind]
  refine ⟨_, _, rfl, ⟨by simpa using h.lpos, r, ?_, ?_, ?_⟩⟩
  · rw [Cs_set h.lpos]
    simpa [insertBeforeArr] using h.ssz
  · rw [Cs_set h.lpos]
    exact l
  · rw [Cn_set h.lpos, hc]
    simp

/-- `counted_pop_front`: `NIL` and no change on the empty list; otherwise
the first element is returned and removed, and the count follows. -/
theorem counted_pop_front_spec {list : Array Counted} {links : Array Link} {xs : List Nat}
    (h : CList list links xs) (fuel : Nat) :
    ∃ r list' links', counted_pop_front list links fuel = some (r, list', links') ∧
      ((xs = [] ∧ r = NIL ∧ list' = list ∧ links' = links) ∨
        (∃ rest, xs = r.toNat :: rest ∧ CList list' links' rest)) := by
  have hsz := h.ring.size_lt
  unfold counted_pop_front
  cases xs with
  | nil =>
    have e := list_pop_front_nil (s := (list.getD 0 (default : Counted)).sentinel) h.at_ fuel
    simp only [e, bind, Option.bind]
    rw [if_neg (by simp)]
    exact ⟨NIL, list, links, rfl, Or.inl ⟨trivial, rfl, rfl, rfl⟩⟩
  | cons x rest =>
    obtain ⟨f, hf, e, r, l⟩ := list_pop_front_cons h.ring
      (s := (list.getD 0 (default : Counted)).sentinel) h.ssz h.at_ fuel
    have hx : x < links.size := ListAt.lt h.ring h.at_ h.ssz x (by simp)
    have hfn : (f != NIL) = true := by
      rw [bne_iff_ne]
      intro c
      have := (nil_iff f).mp c
      unfold NILn at this
      omega
    have hcnt : (list.getD 0 (default : Counted)).size.toNat = rest.length + 1 := h.count
    have hc : ((list.getD 0 (default : Counted)).size - (1 : UInt32)).toNat = rest.length := by
      rw [sub1 _ (by omega), hcnt]
      rfl
    simp only [e, bind, Option.bind]
    rw [if_pos hfn]
    refine ⟨f, _, _, rfl, Or.inr ⟨rest, by rw [hf], ⟨by simpa using h.lpos, r, ?_, ?_, ?_⟩⟩⟩
    · rw [Cs_set h.lpos]
      simpa [unlinkArr] using h.ssz
    · rw [Cs_set h.lpos]
      exact l
    · rw [Cn_set h.lpos, hc]

/-- `counted_pop_back`: `NIL` and no change on the empty list; otherwise
the last element is returned and removed, and the count follows. -/
theorem counted_pop_back_spec {list : Array Counted} {links : Array Link} {xs : List Nat}
    (h : CList list links xs) (fuel : Nat) :
    ∃ r list' links', counted_pop_back list links fuel = some (r, list', links') ∧
      ((xs = [] ∧ r = NIL ∧ list' = list ∧ links' = links) ∨
        (∃ rest, xs = rest ++ [r.toNat] ∧ CList list' links' rest)) := by
  have hsz := h.ring.size_lt
  unfold counted_pop_back
  rcases List.eq_nil_or_concat xs with hx | ⟨rest, x, hx⟩
  · have hat := h.at_
    rw [hx] at hat
    have e := list_pop_back_nil h.ring (s := (list.getD 0 (default : Counted)).sentinel) h.ssz hat
      fuel
    simp only [e, bind, Option.bind]
    rw [if_neg (by simp)]
    exact ⟨NIL, list, links, rfl, Or.inl ⟨hx, rfl, rfl, rfl⟩⟩
  · rw [List.concat_eq_append] at hx
    have hat := h.at_
    have hcnt : (list.getD 0 (default : Counted)).size.toNat = xs.length := h.count
    rw [hx] at hat hcnt
    obtain ⟨f, hf, e, r, l⟩ := list_pop_back_snoc h.ring
      (s := (list.getD 0 (default : Counted)).sentinel) h.ssz hat fuel
    have hxm : x < links.size := ListAt.lt h.ring hat h.ssz x (by simp)
    have hfn : (f != NIL) = true := by
      rw [bne_iff_ne]
      intro c
      have := (nil_iff f).mp c
      unfold NILn at this
      omega
    simp only [List.length_append, List.length_cons, List.length_nil] at hcnt
    have hc : ((list.getD 0 (default : Counted)).size - (1 : UInt32)).toNat = rest.length := by
      rw [sub1 _ (by omega), hcnt]
      rfl
    simp only [e, bind, Option.bind]
    rw [if_pos hfn]
    refine ⟨f, _, _, rfl, Or.inr ⟨rest, by rw [hx, hf], ⟨by simpa using h.lpos, r, ?_, ?_, ?_⟩⟩⟩
    · rw [Cs_set h.lpos]
      simpa [unlinkArr] using h.ssz
    · rw [Cs_set h.lpos]
      exact l
    · rw [Cn_set h.lpos, hc]

/-- `counted_init`: on a ring structure, an in-range unlinked hook `s`
becomes the sentinel of the empty counted list. -/
theorem counted_init_spec {list : Array Counted} {links : Array Link} {s : UInt32}
    (hq : 0 < list.size) (h : Ring links) (hs : s.toNat < links.size)
    (hself : nextOf links s.toNat = s.toNat) (fuel : Nat) :
    ∃ list' links', counted_init list links s fuel = some ((), list', links') ∧
      CList list' links' [] := by
  have hp : prevOf links s.toNat = s.toNat := h.wf.self_prev hs hself
  have hN : ∀ j, nextOf (links.setIfInBounds s.toNat ({ next := s, prev := s } : Link)) j =
      nextOf links j := by
    intro j
    rw [nextOf_set]
    by_cases c : s.toNat = j
    · rw [if_pos ⟨c, hs⟩, ← c, hself]
    · rw [if_neg (fun hc => c hc.1)]
  have hP : ∀ j, prevOf (links.setIfInBounds s.toNat ({ next := s, prev := s } : Link)) j =
      prevOf links j := by
    intro j
    rw [prevOf_set]
    by_cases c : s.toNat = j
    · rw [if_pos ⟨c, hs⟩, ← c, hp]
    · rw [if_neg (fun hc => c hc.1)]
  have hCs : Cs (list.setIfInBounds 0 ({ sentinel := s, size := (0 : UInt32) } : Counted)) =
      s.toNat := by
    unfold Cs
    rw [HashSet.getD_set _ _ _ _ hq]
    simp
  have hCn : Cn (list.setIfInBounds 0 ({ sentinel := s, size := (0 : UInt32) } : Counted)) = 0 := by
    unfold Cn
    rw [HashSet.getD_set _ _ _ _ hq]
    simp
  refine ⟨_, _, rfl, ⟨by simpa using hq, ⟨by simpa using h.size_lt, ?_⟩, ?_, ?_, ?_⟩⟩
  · rw [Array.size_setIfInBounds]
    exact h.wf.congr (fun j _ => hN j) (fun j _ => hP j)
  · rw [hCs, Array.size_setIfInBounds]
    exact hs
  · rw [hCs]
    exact isList_nil.mpr (by rw [hN]; exact hself)
  · rw [hCn]
    rfl

/-- `counted_insert_before`: a hook in range, self-linked and not the
sentinel is inserted at the split point before `pos` (`pos` is the hook
after the split: the first of `l2`, or the sentinel), and the count
follows. -/
theorem counted_insert_before_spec {list : Array Counted} {links : Array Link}
    {l1 l2 : List Nat} {pos i : UInt32} (h : CList list links (l1 ++ l2))
    (hpos : nextOf links (lastOf (Cs list) l1) = pos.toNat) (hi : i.toNat < links.size)
    (hself : nextOf links i.toNat = i.toNat) (hne : i.toNat ≠ Cs list) (fuel : Nat) :
    ∃ list' links', counted_insert_before list links pos i fuel = some ((), list', links') ∧
      CList list' links' (l1 ++ i.toNat :: l2) := by
  obtain ⟨e, r, l⟩ := list_insert_before_refines h.ring h.ssz hi h.at_ hpos hself hne fuel
  have hlen := h.length_lt
  have hsz := h.ring.size_lt
  have hcnt : (list.getD 0 (default : Counted)).size.toNat = (l1 ++ l2).length := h.count
  have hc : ((list.getD 0 (default : Counted)).size + (1 : UInt32)).toNat =
      (l1 ++ l2).length + 1 := by
    rw [add1 _ (by omega), hcnt]
  unfold counted_insert_before
  simp only [e, bind, Option.bind]
  refine ⟨_, _, rfl, ⟨by simpa using h.lpos, r, ?_, ?_, ?_⟩⟩
  · rw [Cs_set h.lpos]
    simpa [insertBeforeArr] using h.ssz
  · rw [Cs_set h.lpos]
    exact l
  · rw [Cn_set h.lpos, hc]
    simp only [List.length_append, List.length_cons]
    omega

/-- `counted_insert_after`: a hook in range, self-linked and not the
sentinel is inserted at the split point after `pos` (`pos` is the last of
`l1`, or the sentinel), and the count follows. -/
theorem counted_insert_after_spec {list : Array Counted} {links : Array Link}
    {l1 l2 : List Nat} {pos i : UInt32} (h : CList list links (l1 ++ l2))
    (hpos : lastOf (Cs list) l1 = pos.toNat) (hi : i.toNat < links.size)
    (hself : nextOf links i.toNat = i.toNat) (hne : i.toNat ≠ Cs list) (fuel : Nat) :
    ∃ list' links', counted_insert_after list links pos i fuel = some ((), list', links') ∧
      CList list' links' (l1 ++ i.toNat :: l2) := by
  obtain ⟨e, r, l⟩ := list_insert_after_refines h.ring h.ssz hi h.at_ hpos hself hne fuel
  have hlen := h.length_lt
  have hsz := h.ring.size_lt
  have hcnt : (list.getD 0 (default : Counted)).size.toNat = (l1 ++ l2).length := h.count
  have hc : ((list.getD 0 (default : Counted)).size + (1 : UInt32)).toNat =
      (l1 ++ l2).length + 1 := by
    rw [add1 _ (by omega), hcnt]
  unfold counted_insert_after
  simp only [e, bind, Option.bind]
  refine ⟨_, _, rfl, ⟨by simpa using h.lpos, r, ?_, ?_, ?_⟩⟩
  · rw [Cs_set h.lpos]
    simpa [insertAfterArr] using h.ssz
  · rw [Cs_set h.lpos]
    exact l
  · rw [Cn_set h.lpos, hc]
    simp only [List.length_append, List.length_cons]
    omega

/-- `counted_erase` of an element: it is removed from the sequence and
left unlinked, and the count follows. -/
theorem counted_erase_spec {list : Array Counted} {links : Array Link} {l1 l2 : List Nat}
    {i : UInt32} (h : CList list links (l1 ++ i.toNat :: l2)) (fuel : Nat) :
    ∃ list' links', counted_erase list links i fuel = some ((), list', links') ∧
      CList list' links' (l1 ++ l2) ∧ nextOf links' i.toNat = i.toNat := by
  have hi : i.toNat < links.size := ListAt.lt h.ring h.at_ h.ssz i.toNat (by simp)
  have hcnt : (list.getD 0 (default : Counted)).size.toNat = (l1 ++ i.toNat :: l2).length :=
    h.count
  simp only [List.length_append, List.length_cons] at hcnt
  have hc : ((list.getD 0 (default : Counted)).size - (1 : UInt32)).toNat =
      l1.length + l2.length := by
    rw [sub1 _ (by omega), hcnt]
    rfl
  refine ⟨_, unlinkArr links i, rfl, ⟨by simpa using h.lpos, ring_unlink h.ring hi, ?_, ?_, ?_⟩,
    (unlink_unlinked h.ring hi).1⟩
  · rw [Cs_set h.lpos, unlinkArr_size]
    exact h.ssz
  · rw [Cs_set h.lpos]
    exact unlink_refines h.ring h.ssz h.at_
  · rw [Cn_set h.lpos, hc]
    simp

/-- `counted_splice`: every element of `src` moves, in order, to the back
of `dst`, `src` is left empty, and both counts follow. The two lists are
lists of one hook array and share no hook. -/
theorem counted_splice_spec {dst src : Array Counted} {links : Array Link} {xs ys : List Nat}
    (hd : CList dst links xs) (hs : CList src links ys)
    (hdisj : ∀ x, x ∈ Cs src :: ys → x ∉ Cs dst :: xs) (fuel : Nat) :
    ∃ dst' src' links', counted_splice dst src links fuel = some ((), dst', src', links') ∧
      CList dst' links' (xs ++ ys) ∧ CList src' links' [] := by
  have hsz := hd.ring.size_lt
  have hlen : (xs.length + 1) + (ys.length + 1) ≤ links.size := by
    have nd : ((Cs dst :: xs) ++ (Cs src :: ys)).Nodup :=
      List.nodup_append.mpr ⟨IsList.nodup_cons hd.at_, IsList.nodup_cons hs.at_,
        fun a ha b hb e => hdisj b hb (e ▸ ha)⟩
    have := length_le_of_nodup_subset (A := (Cs dst :: xs) ++ (Cs src :: ys))
      (B := List.range links.size) nd (fun a ha => List.mem_range.mpr (by
        rcases List.mem_append.mp ha with a1 | a1
        · exact ListAt.lt hd.ring hd.at_ hd.ssz a a1
        · exact ListAt.lt hs.ring hs.at_ hs.ssz a a1))
    simp only [List.length_append, List.length_cons, List.length_range] at this
    omega
  have hcd : (dst.getD 0 (default : Counted)).size.toNat = xs.length := hd.count
  have hcs : (src.getD 0 (default : Counted)).size.toNat = ys.length := hs.count
  have hc : ((dst.getD 0 (default : Counted)).size + (src.getD 0 (default : Counted)).size).toNat
      = xs.length + ys.length := by
    rw [UInt32.toNat_add, hcd, hcs]
    exact Nat.mod_eq_of_lt (by omega)
  unfold counted_splice
  cases ys with
  | nil =>
    have e := list_splice_empty (pos := (dst.getD 0 (default : Counted)).sentinel)
      (src := (src.getD 0 (default : Counted)).sentinel) (isList_nil.mp hs.at_) fuel
    simp only [e, bind, Option.bind]
    refine ⟨_, _, _, rfl, ⟨by simpa using hd.lpos, hd.ring, ?_, ?_, ?_⟩,
      ⟨by simpa using hs.lpos, hs.ring, ?_, ?_, ?_⟩⟩
    · rw [Cs_set hd.lpos]
      exact hd.ssz
    · rw [Cs_set hd.lpos, List.append_nil]
      exact hd.at_
    · rw [Cn_set hd.lpos, hc]
      simp
    · rw [Cs_set hs.lpos]
      exact hs.ssz
    · rw [Cs_set hs.lpos]
      exact hs.at_
    · rw [Cn_set hs.lpos]
      rfl
  | cons y ys =>
    obtain ⟨e, r, ld, ls⟩ := list_splice_refines hd.ring
      (pos := (dst.getD 0 (default : Counted)).sentinel)
      (src := (src.getD 0 (default : Counted)).sentinel) (dst := Cs dst) (l1 := xs) (l2 := [])
      hs.ssz hd.ssz hs.at_ (by rw [List.append_nil]; exact hd.at_) (IsList.close hd.at_)
      (by rw [List.append_nil]; exact hdisj) fuel
    simp only [e, bind, Option.bind]
    refine ⟨_, _, _, rfl, ⟨by simpa using hd.lpos, r, ?_, ?_, ?_⟩,
      ⟨by simpa using hs.lpos, r, ?_, ?_, ?_⟩⟩
    · rw [Cs_set hd.lpos, spliceArr_size]
      exact hd.ssz
    · rw [Cs_set hd.lpos]
      simpa using ld
    · rw [Cn_set hd.lpos, hc]
      simp
    · rw [Cs_set hs.lpos, spliceArr_size]
      exact hs.ssz
    · rw [Cs_set hs.lpos]
      exact ls
    · rw [Cn_set hs.lpos]
      rfl

end Oak.Stdlib.Intrusive.CountedList
