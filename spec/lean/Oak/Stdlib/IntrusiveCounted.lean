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

Not proved: `counted_init`, `counted_insert_before`,
`counted_insert_after`, `counted_erase`, `counted_splice`.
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

end Oak.Stdlib.Intrusive.CountedList
