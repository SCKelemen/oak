import Oak.Stdlib.IntrusiveExtracted
import Oak.Stdlib.IntrusiveRing

/-!
# Oak.Stdlib.IntrusiveListLaws — laws of the extracted doubly linked list

Universal theorems about the Lean image of `stdlib/intrusive.oak` and
`stdlib/intrusive_list.oak` (`IntrusiveExtracted.lean`), for every hook
array, every index and every fuel. The abstract side is
`Oak.Stdlib.IntrusiveRing`:

* `Ring links`: the whole hook array is a disjoint union of rings (`next`
  and `prev` are inverse bijections on its indices). `links_init`
  establishes it; insert, unlink, pop and splice preserve it.
* `ListAt links s xs`: the list with sentinel `s` denotes the sequence
  `xs`.

For each loop-free operation there are four kinds of statement: what the
extracted function returns (an explicit array), that it preserves `Ring`,
that it refines the sequence operation (push_front is cons, push_back is
snoc, insertion at a split point, unlink removes exactly that element,
pop_front is the tail, splice is append), and the frame (every other list
of the same hook array denotes what it did; hooks other than the two or
three touched are unchanged). Safe mode is characterized completely: each
`list_try_*` returns the stated error and the array unchanged, or `Ok`
and the normal-mode result.

Not proved here: the loops other than `links_init`, and
`list_splice_range` (`IntrusiveListRange.lean`). `IntrusiveListLoops.lean`
states which of the loops are proved; for the rest the evidence is the differential test
`TestE2EStdlibIntrusiveListTrace` and the decided cases at the end of this
file.
-/

namespace Oak.Stdlib.Intrusive

open Oak.Stdlib.IntrusiveRing

/-- The `next` array of a hook array, as a function on indices. -/
def nextOf (links : Array Link) (j : Nat) : Nat := (links.getD j default).next.toNat

/-- The `prev` array of a hook array, as a function on indices. -/
def prevOf (links : Array Link) (j : Nat) : Nat := (links.getD j default).prev.toNat

theorem getD_set (a : Array Link) (k j : Nat) (v : Link) :
    (a.setIfInBounds k v).getD j default = if k = j ∧ k < a.size then v else a.getD j default := by
  simp only [Array.getD, Array.size_setIfInBounds]
  by_cases hj : j < a.size
  · by_cases hk : k = j
    · subst hk
      simp [hj]
    · simp [hj, hk]
  · by_cases hk : k = j
    · subst hk
      simp [hj]
    · simp [hj, hk]

theorem nextOf_set (a : Array Link) (k j : Nat) (v : Link) :
    nextOf (a.setIfInBounds k v) j = if k = j ∧ k < a.size then v.next.toNat else nextOf a j := by
  unfold nextOf
  rw [getD_set]
  split <;> rfl

theorem prevOf_set (a : Array Link) (k j : Nat) (v : Link) :
    prevOf (a.setIfInBounds k v) j = if k = j ∧ k < a.size then v.prev.toNat else prevOf a j := by
  unfold prevOf
  rw [getD_set]
  split <;> rfl

theorem getD_next (a : Array Link) (j : Nat) : (a.getD j default).next.toNat = nextOf a j := rfl
theorem getD_prev (a : Array Link) (j : Nat) : (a.getD j default).prev.toNat = prevOf a j := rfl

/-- The whole-array invariant: the size fits the u32 index type and the
hooks form a disjoint union of rings. -/
structure Ring (links : Array Link) : Prop where
  size_lt : links.size < 4294967296
  wf : WF links.size (nextOf links) (prevOf links)

/-- The list with sentinel `s` denotes the sequence `xs`. -/
def ListAt (links : Array Link) (s : Nat) (xs : List Nat) : Prop := IsList (nextOf links) s xs

theorem Ring.next_lt {links : Array Link} (h : Ring links) {j : Nat} (hj : j < links.size) :
    nextOf links j < links.size := h.wf.nlt j hj

theorem Ring.prev_lt {links : Array Link} (h : Ring links) {j : Nat} (hj : j < links.size) :
    prevOf links j < links.size := h.wf.plt j hj

theorem ListAt.lt {links : Array Link} (h : Ring links) {s : Nat} {xs : List Nat}
    (hl : ListAt links s xs) (hs : s < links.size) : ∀ x, x ∈ s :: xs → x < links.size :=
  IsList.lt h.wf hl hs

/-! ## Unlink (auto-unlink, erase with reset) -/

/-- The array `list_unlink` returns. -/
def unlinkArr (links : Array Link) (i : UInt32) : Array Link :=
  let node : Link := links.getD i.toNat default
  let l1 := links.setIfInBounds node.prev.toNat { (links.getD node.prev.toNat default) with next := node.next }
  let l2 := l1.setIfInBounds node.next.toNat { (l1.getD node.next.toNat default) with prev := node.prev }
  l2.setIfInBounds i.toNat ({ next := i, prev := i } : Link)

theorem list_unlink_eq (links : Array Link) (i : UInt32) (fuel : Nat) :
    list_unlink links i fuel = some ((), unlinkArr links i) := rfl

@[simp] theorem unlinkArr_size (links : Array Link) (i : UInt32) :
    (unlinkArr links i).size = links.size := by
  simp [unlinkArr]

theorem nextOf_unlinkArr {links : Array Link} (h : Ring links) {i : UInt32}
    (hi : i.toNat < links.size) (j : Nat) :
    nextOf (unlinkArr links i) j =
      if j = i.toNat then i.toNat else if j = prevOf links i.toNat then nextOf links i.toNat
      else nextOf links j := by
  have hp := h.prev_lt hi
  have hn := h.next_lt hi
  simp only [unlinkArr, nextOf_set, getD_next, getD_prev, Array.size_setIfInBounds]
  by_cases h1 : j = i.toNat
  · subst h1
    ring_cases
  · by_cases h2 : j = prevOf links i.toNat
    · subst h2
      ring_cases
    · by_cases h3 : j = nextOf links i.toNat
      · subst h3
        ring_cases
      · ring_cases

theorem prevOf_unlinkArr {links : Array Link} (h : Ring links) {i : UInt32}
    (hi : i.toNat < links.size) (j : Nat) :
    prevOf (unlinkArr links i) j =
      if j = i.toNat then i.toNat else if j = nextOf links i.toNat then prevOf links i.toNat
      else prevOf links j := by
  have hp := h.prev_lt hi
  have hn := h.next_lt hi
  simp only [unlinkArr, prevOf_set, getD_next, getD_prev, Array.size_setIfInBounds]
  by_cases h1 : j = i.toNat
  · subst h1
    ring_cases
  · by_cases h2 : j = prevOf links i.toNat
    · subst h2
      ring_cases
    · by_cases h3 : j = nextOf links i.toNat
      · subst h3
        ring_cases
      · ring_cases

/-- Unlink preserves the ring invariant, whatever the hook's state. -/
theorem ring_unlink {links : Array Link} (h : Ring links) {i : UInt32} (hi : i.toNat < links.size) :
    Ring (unlinkArr links i) where
  size_lt := by rw [unlinkArr_size]; exact h.size_lt
  wf := by
    rw [unlinkArr_size]
    exact wf_unlink h.wf hi (nextOf_unlinkArr h hi) (prevOf_unlinkArr h hi)

/-- After unlink the hook is in the unlinked state. -/
theorem unlink_unlinked {links : Array Link} (h : Ring links) {i : UInt32} (hi : i.toNat < links.size) :
    nextOf (unlinkArr links i) i.toNat = i.toNat ∧ prevOf (unlinkArr links i) i.toNat = i.toNat := by
  rw [nextOf_unlinkArr h hi, prevOf_unlinkArr h hi]
  simp

/-- Unlink refines removal: the list that held `i` denotes its sequence
without `i`. -/
theorem unlink_refines {links : Array Link} (h : Ring links) {i : UInt32} {s : Nat}
    {l1 l2 : List Nat} (hs : s < links.size) (hl : ListAt links s (l1 ++ i.toNat :: l2)) :
    ListAt (unlinkArr links i) s (l1 ++ l2) := by
  have hlt := hl.lt h hs
  have hi : i.toNat < links.size := hlt _ (by simp)
  have hlast : lastOf s l1 < links.size := by
    apply hlt
    rcases List.mem_cons.mp (lastOf_mem_cons s l1) with e | e
    · simp [e]
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ e)
  have hprev : prevOf links i.toNat = lastOf s l1 := IsList.prev_at_split h.wf hl hlast
  have hne : lastOf s l1 ≠ i.toNat := by
    intro e
    have hnd : (s :: l1 ++ i.toNat :: l2).Nodup := hl.nodup_cons
    exact (List.nodup_append.mp hnd).2.2 _ (lastOf_mem_cons s l1) _ (by simp) e
  refine isList_remove hl ?_ ?_
  · rw [nextOf_unlinkArr h hi, hprev]
    simp [hne]
  · intro j hj1 hj2
    rw [nextOf_unlinkArr h hi, hprev]
    simp [hj1, hj2]

/-- The frame of unlink: a list that does not hold `i` denotes what it
did. -/
theorem unlink_frame {links : Array Link} (h : Ring links) {i : UInt32} {s : Nat} {xs : List Nat}
    (hi : i.toNat < links.size) (hl : ListAt links s xs) (hnot : i.toNat ∉ s :: xs) :
    ListAt (unlinkArr links i) s xs := by
  refine isList_frame (fun x hx => ?_) hl
  rw [nextOf_unlinkArr h hi]
  have h1 : x ≠ i.toNat := fun e => hnot (e ▸ hx)
  have h2 : x ≠ prevOf links i.toNat := by
    intro e
    have := hl.next_mem hx
    rw [e, h.wf.np _ hi] at this
    exact hnot this
  simp [h1, h2]

/-- Hooks other than `i` and its two neighbors are untouched. -/
theorem unlink_hooks_frame {links : Array Link} {i : UInt32} {j : Nat}
    (h1 : j ≠ i.toNat) (h2 : j ≠ prevOf links i.toNat) (h3 : j ≠ nextOf links i.toNat) :
    (unlinkArr links i).getD j default = links.getD j default := by
  simp only [unlinkArr, getD_set, getD_next, getD_prev]
  ring_cases

/-- Unlinking an unlinked hook changes no hook's links: the operation is
total on initialized hooks. -/
theorem unlink_noop {links : Array Link} (h : Ring links) {i : UInt32} (hi : i.toNat < links.size)
    (hself : nextOf links i.toNat = i.toNat) (j : Nat) :
    nextOf (unlinkArr links i) j = nextOf links j ∧ prevOf (unlinkArr links i) j = prevOf links j := by
  have hp : prevOf links i.toNat = i.toNat := h.wf.self_prev hi hself
  rw [nextOf_unlinkArr h hi, prevOf_unlinkArr h hi, hp, hself]
  by_cases h1 : j = i.toNat
  · subst h1
    simp [hself, hp]
  · simp [h1]

/-- `list_erase` followed by `list_init` of the same hook is `list_unlink`:
normal-mode erase leaves only the erased hook's own links stale. -/
theorem list_erase_then_init (links : Array Link) (i : UInt32) (fuel : Nat) :
    (list_erase links i fuel).bind (fun r => list_init r.2 i fuel) = list_unlink links i fuel := rfl

/-! ## Pop -/

theorem toNat_ne {a b : UInt32} (h : a.toNat ≠ b.toNat) : a ≠ b := fun e => h (e ▸ rfl)

/-- pop_front on a non-empty list returns the first element and leaves
the tail. -/
theorem list_pop_front_cons {links : Array Link} (h : Ring links) {s : UInt32} {x : Nat}
    {xs : List Nat} (hs : s.toNat < links.size) (hl : ListAt links s.toNat (x :: xs)) (fuel : Nat) :
    ∃ f : UInt32, f.toNat = x ∧
      list_pop_front links s fuel = some (f, unlinkArr links f) ∧
      Ring (unlinkArr links f) ∧ ListAt (unlinkArr links f) s.toNat xs := by
  have hx : nextOf links s.toNat = x := hl.head
  refine ⟨(links.getD s.toNat default).next, hx, ?_, ?_, ?_⟩
  · have hne : (links.getD s.toNat default).next ≠ s := by
      apply toNat_ne
      show nextOf links s.toNat ≠ s.toNat
      rw [hx]
      intro e
      exact hl.fresh (by simp [e])
    unfold list_pop_front
    generalize (links.getD s.toNat default).next = f at hne
    simp [list_unlink_eq, hne]
  · exact ring_unlink h (by show nextOf links s.toNat < links.size; exact h.next_lt hs)
  · have hl' : ListAt links s.toNat ([] ++ ((links.getD s.toNat default).next.toNat :: xs)) := by
      show ListAt links s.toNat (nextOf links s.toNat :: xs)
      rw [hx]
      exact hl
    exact unlink_refines h hs hl'

/-- pop_front on an empty list returns NIL and changes nothing. -/
theorem list_pop_front_nil {links : Array Link} {s : UInt32} (hl : ListAt links s.toNat [])
    (fuel : Nat) : list_pop_front links s fuel = some (NIL, links) := by
  have hx : nextOf links s.toNat = s.toNat := isList_nil.mp hl
  have he : (links.getD s.toNat default).next = s := UInt32.toNat_inj.mp hx
  unfold list_pop_front
  rw [he]
  simp

/-- pop_back on a non-empty list returns the last element and leaves the
rest. -/
theorem list_pop_back_snoc {links : Array Link} (h : Ring links) {s : UInt32} {x : Nat}
    {xs : List Nat} (hs : s.toNat < links.size) (hl : ListAt links s.toNat (xs ++ [x])) (fuel : Nat) :
    ∃ b : UInt32, b.toNat = x ∧
      list_pop_back links s fuel = some (b, unlinkArr links b) ∧
      Ring (unlinkArr links b) ∧ ListAt (unlinkArr links b) s.toNat xs := by
  have hx : prevOf links s.toNat = x := by
    have hc := hl.close
    rw [lastOf_append] at hc
    simp only [lastOf_cons, lastOf_nil] at hc
    have hxlt : x < links.size := hl.lt h hs x (by simp)
    have := h.wf.pn x hxlt
    rw [hc] at this
    exact this
  refine ⟨(links.getD s.toNat default).prev, hx, ?_, ?_, ?_⟩
  · have hne : (links.getD s.toNat default).prev ≠ s := by
      apply toNat_ne
      show prevOf links s.toNat ≠ s.toNat
      rw [hx]
      intro e
      exact hl.fresh (by simp [e])
    unfold list_pop_back
    generalize (links.getD s.toNat default).prev = b at hne
    simp [list_unlink_eq, hne]
  · exact ring_unlink h (by show prevOf links s.toNat < links.size; exact h.prev_lt hs)
  · have hl' : ListAt links s.toNat (xs ++ ((links.getD s.toNat default).prev.toNat :: [])) := by
      show ListAt links s.toNat (xs ++ [prevOf links s.toNat])
      rw [hx]
      exact hl
    have := unlink_refines h hs hl'
    rw [List.append_nil] at this
    exact this

/-- pop_back on an empty list returns NIL and changes nothing. -/
theorem list_pop_back_nil {links : Array Link} (h : Ring links) {s : UInt32}
    (hs : s.toNat < links.size) (hl : ListAt links s.toNat []) (fuel : Nat) :
    list_pop_back links s fuel = some (NIL, links) := by
  have hx : prevOf links s.toNat = s.toNat := h.wf.self_prev hs (isList_nil.mp hl)
  have he : (links.getD s.toNat default).prev = s := UInt32.toNat_inj.mp hx
  unfold list_pop_back
  rw [he]
  simp

/-! ## Insert -/

/-- What an insertion did, stated against the hook `b` the new hook `i`
was linked after. `list_insert_after` gives it with `b = pos`,
`list_insert_before` with `b = prev[pos]`. -/
structure InsertedAfter (links links' : Array Link) (b i : Nat) : Prop where
  size : links'.size = links.size
  next : ∀ j, nextOf links' j = if j = b then i else if j = i then nextOf links b else nextOf links j
  prev : ∀ j, prevOf links' j = if j = nextOf links b then i else if j = i then b else prevOf links j
  hooks : ∀ j, j ≠ i → j ≠ b → j ≠ nextOf links b → links'.getD j default = links.getD j default

/-- Inserting an unlinked hook preserves the ring invariant. -/
theorem InsertedAfter.ring {links links' : Array Link} {b i : Nat} (hins : InsertedAfter links links' b i)
    (h : Ring links) (hb : b < links.size) (hi : i < links.size) (hself : nextOf links i = i)
    (hne : i ≠ b) : Ring links' where
  size_lt := by rw [hins.size]; exact h.size_lt
  wf := by
    rw [hins.size]
    exact wf_insert h.wf hb hi hself hne hins.next hins.prev

/-- Insertion refines insertion into the sequence at the split point after
`b`. -/
theorem InsertedAfter.refines {links links' : Array Link} {b i s : Nat} {l1 l2 : List Nat}
    (hins : InsertedAfter links links' b i) (hl : ListAt links s (l1 ++ l2)) (hb : lastOf s l1 = b)
    (hself : nextOf links i = i) (hne : i ≠ s) : ListAt links' s (l1 ++ i :: l2) := by
  have hi_not : i ∉ s :: (l1 ++ l2) := by
    intro hm
    rcases List.mem_cons.mp hm with e | e
    · exact hne e
    · exact hl.not_mem_of_self hself hne e
  subst hb
  have hbi : i ≠ lastOf s l1 := by
    intro e
    apply hi_not
    rw [e]
    rcases List.mem_cons.mp (lastOf_mem_cons s l1) with e2 | e2
    · simp [e2]
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ e2)
  refine isList_insert hl hi_not ?_ ?_ ?_
  · rw [hins.next]
    simp
  · rw [hins.next]
    simp [hbi]
  · intro j h1 h2
    rw [hins.next]
    simp [h1, h2]

/-- The frame of insertion: a list holding neither the position nor the
new hook denotes what it did. -/
theorem InsertedAfter.frame {links links' : Array Link} {b i s : Nat} {xs : List Nat}
    (hins : InsertedAfter links links' b i) (hl : ListAt links s xs) (hb : b ∉ s :: xs)
    (hi : i ∉ s :: xs) : ListAt links' s xs := by
  refine isList_frame (fun x hx => ?_) hl
  rw [hins.next]
  have h1 : x ≠ b := fun e => hb (e ▸ hx)
  have h2 : x ≠ i := fun e => hi (e ▸ hx)
  simp [h1, h2]

/-- The array `list_insert_after` returns. -/
def insertAfterArr (links : Array Link) (pos i : UInt32) : Array Link :=
  let after : UInt32 := (links.getD pos.toNat default).next
  let l1 := links.setIfInBounds i.toNat ({ next := after, prev := pos } : Link)
  let l2 := l1.setIfInBounds after.toNat { (l1.getD after.toNat default) with prev := i }
  l2.setIfInBounds pos.toNat { (l2.getD pos.toNat default) with next := i }

/-- The array `list_insert_before` returns. -/
def insertBeforeArr (links : Array Link) (pos i : UInt32) : Array Link :=
  let before : UInt32 := (links.getD pos.toNat default).prev
  let l1 := links.setIfInBounds i.toNat ({ next := pos, prev := before } : Link)
  let l2 := l1.setIfInBounds before.toNat { (l1.getD before.toNat default) with next := i }
  l2.setIfInBounds pos.toNat { (l2.getD pos.toNat default) with prev := i }

theorem list_insert_after_eq (links : Array Link) (pos i : UInt32) (fuel : Nat) :
    list_insert_after links pos i fuel = some ((), insertAfterArr links pos i) := rfl

theorem list_insert_before_eq (links : Array Link) (pos i : UInt32) (fuel : Nat) :
    list_insert_before links pos i fuel = some ((), insertBeforeArr links pos i) := rfl

theorem list_push_front_eq (links : Array Link) (s i : UInt32) (fuel : Nat) :
    list_push_front links s i fuel = some ((), insertAfterArr links s i) := rfl

theorem list_push_back_eq (links : Array Link) (s i : UInt32) (fuel : Nat) :
    list_push_back links s i fuel = some ((), insertBeforeArr links s i) := rfl

theorem insertedAfter_after {links : Array Link} (h : Ring links) {pos i : UInt32}
    (hpos : pos.toNat < links.size) (hi : i.toNat < links.size) :
    InsertedAfter links (insertAfterArr links pos i) pos.toNat i.toNat where
  size := by simp [insertAfterArr]
  next := fun j => by
    have ha := h.next_lt hpos
    simp only [insertAfterArr, nextOf_set, getD_next, Array.size_setIfInBounds]
    by_cases h1 : j = pos.toNat
    · subst h1
      ring_cases
    · by_cases h2 : j = i.toNat
      · subst h2
        ring_cases
      · by_cases h3 : j = nextOf links pos.toNat
        · subst h3
          ring_cases
        · ring_cases
  prev := fun j => by
    have ha := h.next_lt hpos
    simp only [insertAfterArr, prevOf_set, getD_next, getD_prev, Array.size_setIfInBounds]
    by_cases h1 : j = pos.toNat
    · subst h1
      ring_cases
    · by_cases h2 : j = i.toNat
      · subst h2
        ring_cases
      · by_cases h3 : j = nextOf links pos.toNat
        · subst h3
          ring_cases
        · ring_cases
  hooks := fun j h1 h2 h3 => by
    simp only [insertAfterArr, getD_set, getD_next]
    ring_cases

theorem insertedAfter_before {links : Array Link} (h : Ring links) {pos i : UInt32}
    (hpos : pos.toNat < links.size) (hi : i.toNat < links.size) :
    InsertedAfter links (insertBeforeArr links pos i) (prevOf links pos.toNat) i.toNat where
  size := by simp [insertBeforeArr]
  next := fun j => by
    have hb := h.prev_lt hpos
    rw [h.wf.np _ hpos]
    simp only [insertBeforeArr, nextOf_set, getD_next, getD_prev, Array.size_setIfInBounds]
    by_cases h1 : j = pos.toNat
    · subst h1
      ring_cases
    · by_cases h2 : j = i.toNat
      · subst h2
        ring_cases
      · by_cases h3 : j = prevOf links pos.toNat
        · subst h3
          ring_cases
        · ring_cases
  prev := fun j => by
    have hb := h.prev_lt hpos
    rw [h.wf.np _ hpos]
    simp only [insertBeforeArr, prevOf_set, getD_prev, Array.size_setIfInBounds]
    by_cases h1 : j = pos.toNat
    · subst h1
      ring_cases
    · by_cases h2 : j = i.toNat
      · subst h2
        ring_cases
      · by_cases h3 : j = prevOf links pos.toNat
        · subst h3
          ring_cases
        · ring_cases
  hooks := fun j h1 h2 h3 => by
    rw [h.wf.np _ hpos] at h3
    simp only [insertBeforeArr, getD_set, getD_prev]
    ring_cases

/-- push_front is cons. -/
theorem list_push_front_refines {links : Array Link} (h : Ring links) {s i : UInt32} {xs : List Nat}
    (hs : s.toNat < links.size) (hi : i.toNat < links.size) (hl : ListAt links s.toNat xs)
    (hself : nextOf links i.toNat = i.toNat) (hne : i.toNat ≠ s.toNat) (fuel : Nat) :
    list_push_front links s i fuel = some ((), insertAfterArr links s i) ∧
      Ring (insertAfterArr links s i) ∧ ListAt (insertAfterArr links s i) s.toNat (i.toNat :: xs) := by
  have hins := insertedAfter_after h hs hi
  exact ⟨rfl, hins.ring h hs hi hself hne, hins.refines (l1 := []) hl rfl hself hne⟩

/-- push_back is snoc. -/
theorem list_push_back_refines {links : Array Link} (h : Ring links) {s i : UInt32} {xs : List Nat}
    (hs : s.toNat < links.size) (hi : i.toNat < links.size) (hl : ListAt links s.toNat xs)
    (hself : nextOf links i.toNat = i.toNat) (hne : i.toNat ≠ s.toNat) (fuel : Nat) :
    list_push_back links s i fuel = some ((), insertBeforeArr links s i) ∧
      Ring (insertBeforeArr links s i) ∧
      ListAt (insertBeforeArr links s i) s.toNat (xs ++ [i.toNat]) := by
  have hins := insertedAfter_before h hs hi
  have hlast : lastOf s.toNat xs < links.size := hl.lt h hs _ (lastOf_mem_cons _ xs)
  have hb : lastOf s.toNat xs = prevOf links s.toNat := by
    have := h.wf.pn _ hlast
    rw [hl.close] at this
    exact this.symm
  have hne' : i.toNat ≠ prevOf links s.toNat := by
    intro e
    have hmem : i.toNat ∈ s.toNat :: xs := by
      rw [e, ← hb]
      exact lastOf_mem_cons _ xs
    rcases List.mem_cons.mp hmem with e2 | e2
    · exact hne e2
    · exact hl.not_mem_of_self hself hne e2
  have hl' : ListAt links s.toNat (xs ++ []) := by simpa using hl
  exact ⟨rfl, hins.ring h (h.prev_lt hs) hi hself hne', hins.refines hl' hb hself hne⟩

/-- insert_after refines insertion at the split point after `pos`. -/
theorem list_insert_after_refines {links : Array Link} (h : Ring links) {pos i : UInt32} {s : Nat}
    {l1 l2 : List Nat} (hs : s < links.size) (hi : i.toNat < links.size)
    (hl : ListAt links s (l1 ++ l2)) (hpos : lastOf s l1 = pos.toNat)
    (hself : nextOf links i.toNat = i.toNat) (hne : i.toNat ≠ s) (fuel : Nat) :
    list_insert_after links pos i fuel = some ((), insertAfterArr links pos i) ∧
      Ring (insertAfterArr links pos i) ∧ ListAt (insertAfterArr links pos i) s (l1 ++ i.toNat :: l2) := by
  have hmem : pos.toNat ∈ s :: (l1 ++ l2) := by
    rw [← hpos]
    rcases List.mem_cons.mp (lastOf_mem_cons s l1) with e | e
    · simp [e]
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ e)
  have hposlt : pos.toNat < links.size := hl.lt h hs _ hmem
  have hins := insertedAfter_after h hposlt hi
  have hne' : i.toNat ≠ pos.toNat := by
    intro e
    rw [← e] at hmem
    rcases List.mem_cons.mp hmem with e2 | e2
    · exact hne e2
    · exact hl.not_mem_of_self hself hne e2
  exact ⟨rfl, hins.ring h hposlt hi hself hne', hins.refines hl hpos hself hne⟩

/-- insert_before refines insertion at the split point before `pos`: `pos`
is the hook after the split (the first of `l2`, or the sentinel). -/
theorem list_insert_before_refines {links : Array Link} (h : Ring links) {pos i : UInt32} {s : Nat}
    {l1 l2 : List Nat} (hs : s < links.size) (hi : i.toNat < links.size)
    (hl : ListAt links s (l1 ++ l2)) (hpos : nextOf links (lastOf s l1) = pos.toNat)
    (hself : nextOf links i.toNat = i.toNat) (hne : i.toNat ≠ s) (fuel : Nat) :
    list_insert_before links pos i fuel = some ((), insertBeforeArr links pos i) ∧
      Ring (insertBeforeArr links pos i) ∧
      ListAt (insertBeforeArr links pos i) s (l1 ++ i.toNat :: l2) := by
  have hmem : lastOf s l1 ∈ s :: (l1 ++ l2) := by
    rcases List.mem_cons.mp (lastOf_mem_cons s l1) with e | e
    · simp [e]
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ e)
  have hlast : lastOf s l1 < links.size := hl.lt h hs _ hmem
  have hposlt : pos.toNat < links.size := by
    rw [← hpos]
    exact h.next_lt hlast
  have hb : lastOf s l1 = prevOf links pos.toNat := by
    have := h.wf.pn _ hlast
    rw [hpos] at this
    exact this.symm
  have hins := insertedAfter_before h hposlt hi
  have hne' : i.toNat ≠ prevOf links pos.toNat := by
    intro e
    rw [hb, ← e] at hmem
    rcases List.mem_cons.mp hmem with e2 | e2
    · exact hne e2
    · exact hl.not_mem_of_self hself hne e2
  exact ⟨rfl, hins.ring h (h.prev_lt hposlt) hi hself hne', hins.refines hl hb hself hne⟩

/-! ## Splice -/

/-- The array `list_splice` returns when the source list is not empty. -/
def spliceArr (links : Array Link) (pos src : UInt32) : Array Link :=
  let first : UInt32 := (links.getD src.toNat default).next
  let last : UInt32 := (links.getD src.toNat default).prev
  let before : UInt32 := (links.getD pos.toNat default).prev
  let l1 := links.setIfInBounds before.toNat { (links.getD before.toNat default) with next := first }
  let l2 := l1.setIfInBounds first.toNat { (l1.getD first.toNat default) with prev := before }
  let l3 := l2.setIfInBounds last.toNat { (l2.getD last.toNat default) with next := pos }
  let l4 := l3.setIfInBounds pos.toNat { (l3.getD pos.toNat default) with prev := last }
  l4.setIfInBounds src.toNat ({ next := src, prev := src } : Link)

theorem list_splice_nonempty {links : Array Link} {pos src : UInt32}
    (hne : nextOf links src.toNat ≠ src.toNat) (fuel : Nat) :
    list_splice links pos src fuel = some ((), spliceArr links pos src) := by
  have hne' : (links.getD src.toNat default).next ≠ src := toNat_ne hne
  unfold list_splice
  simp only [bne_iff_ne, ne_eq, hne', not_false_eq_true, ↓reduceIte]
  rfl

/-- Splicing an empty list changes nothing. -/
theorem list_splice_empty {links : Array Link} {pos src : UInt32}
    (he : nextOf links src.toNat = src.toNat) (fuel : Nat) :
    list_splice links pos src fuel = some ((), links) := by
  have he' : (links.getD src.toNat default).next = src := UInt32.toNat_inj.mp he
  unfold list_splice
  rw [he']
  simp

@[simp] theorem spliceArr_size (links : Array Link) (pos src : UInt32) :
    (spliceArr links pos src).size = links.size := by
  simp [spliceArr]

theorem nextOf_spliceArr {links : Array Link} (h : Ring links) {pos src : UInt32}
    (hpos : pos.toNat < links.size) (hsrc : src.toNat < links.size) (j : Nat) :
    nextOf (spliceArr links pos src) j =
      if j = src.toNat then src.toNat else if j = prevOf links src.toNat then pos.toNat
      else if j = prevOf links pos.toNat then nextOf links src.toNat else nextOf links j := by
  have h1 := h.next_lt hsrc
  have h2 := h.prev_lt hsrc
  have h3 := h.prev_lt hpos
  simp only [spliceArr, nextOf_set, getD_next, getD_prev, Array.size_setIfInBounds]
  by_cases c1 : j = src.toNat
  · subst c1
    ring_cases
  · by_cases c2 : j = prevOf links src.toNat
    · subst c2
      ring_cases
    · by_cases c3 : j = prevOf links pos.toNat
      · subst c3
        ring_cases
      · by_cases c4 : j = nextOf links src.toNat
        · subst c4
          ring_cases
        · by_cases c5 : j = pos.toNat
          · subst c5
            ring_cases
          · ring_cases

theorem prevOf_spliceArr {links : Array Link} (h : Ring links) {pos src : UInt32}
    (hpos : pos.toNat < links.size) (hsrc : src.toNat < links.size) (j : Nat) :
    prevOf (spliceArr links pos src) j =
      if j = src.toNat then src.toNat else if j = pos.toNat then prevOf links src.toNat
      else if j = nextOf links src.toNat then prevOf links pos.toNat else prevOf links j := by
  have h1 := h.next_lt hsrc
  have h2 := h.prev_lt hsrc
  have h3 := h.prev_lt hpos
  simp only [spliceArr, prevOf_set, getD_next, getD_prev, Array.size_setIfInBounds]
  by_cases c1 : j = src.toNat
  · subst c1
    ring_cases
  · by_cases c2 : j = prevOf links src.toNat
    · subst c2
      by_cases c0 : prevOf links pos.toNat = prevOf links src.toNat
      · rw [c0]
        ring_cases
      · ring_cases
    · by_cases c3 : j = prevOf links pos.toNat
      · subst c3
        ring_cases
      · by_cases c4 : j = nextOf links src.toNat
        · subst c4
          ring_cases
        · by_cases c5 : j = pos.toNat
          · subst c5
            ring_cases
          · ring_cases

/-- Splice preserves the ring invariant whenever the position is not the
source sentinel or the source's first element. -/
theorem ring_splice {links : Array Link} (h : Ring links) {pos src : UInt32}
    (hpos : pos.toNat < links.size) (hsrc : src.toNat < links.size) (hne : pos.toNat ≠ src.toNat)
    (hfirst : pos.toNat ≠ nextOf links src.toNat) (hnonempty : nextOf links src.toNat ≠ src.toNat) :
    Ring (spliceArr links pos src) where
  size_lt := by rw [spliceArr_size]; exact h.size_lt
  wf := by
    rw [spliceArr_size]
    exact wf_splice h.wf hpos hsrc hne hfirst hnonempty (nextOf_spliceArr h hpos hsrc)
      (prevOf_spliceArr h hpos hsrc)

/-- Splice is append at a split point: every element of the non-empty list
`src` moves, in order, to before `pos` in the disjoint list `dst`, and
`src` is left empty. With `l2 = []` (`pos` the sentinel of `dst`) the
result is `l1 ++ ys`. -/
theorem list_splice_refines {links : Array Link} (h : Ring links) {pos src : UInt32} {dst y : Nat}
    {ys l1 l2 : List Nat} (hsrc : src.toNat < links.size) (hdst : dst < links.size)
    (hs : ListAt links src.toNat (y :: ys)) (hd : ListAt links dst (l1 ++ l2))
    (hpos : nextOf links (lastOf dst l1) = pos.toNat)
    (hdisj : ∀ x, x ∈ src.toNat :: y :: ys → x ∉ dst :: (l1 ++ l2)) (fuel : Nat) :
    list_splice links pos src fuel = some ((), spliceArr links pos src) ∧
      Ring (spliceArr links pos src) ∧
      ListAt (spliceArr links pos src) dst (l1 ++ (y :: ys) ++ l2) ∧
      ListAt (spliceArr links pos src) src.toNat [] := by
  have hbmem : lastOf dst l1 ∈ dst :: (l1 ++ l2) := by
    rcases List.mem_cons.mp (lastOf_mem_cons dst l1) with e | e
    · simp [e]
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ e)
  have hblt : lastOf dst l1 < links.size := hd.lt h hdst _ hbmem
  have hposlt : pos.toNat < links.size := by
    rw [← hpos]
    exact h.next_lt hblt
  have hposmem : pos.toNat ∈ dst :: (l1 ++ l2) := by
    rw [← hpos]
    exact hd.next_mem hbmem
  have hfirst : nextOf links src.toNat = y := hs.head
  have hlastlt : lastOf y ys < links.size :=
    hs.lt h hsrc _ (List.mem_cons_of_mem _ (lastOf_mem_cons y ys))
  have hlast : prevOf links src.toNat = lastOf y ys := by
    have := h.wf.pn _ hlastlt
    have hc : nextOf links (lastOf y ys) = src.toNat := hs.close
    rw [hc] at this
    exact this
  have hbefore : prevOf links pos.toNat = lastOf dst l1 := by
    have := h.wf.pn _ hblt
    rw [hpos] at this
    exact this
  have hnonempty : nextOf links src.toNat ≠ src.toNat := by
    rw [hfirst]
    intro e
    exact hs.fresh (by simp [e])
  have hne : pos.toNat ≠ src.toNat := fun e => hdisj src.toNat (by simp) (e ▸ hposmem)
  have hpf : pos.toNat ≠ nextOf links src.toNat := by
    rw [hfirst]
    intro e
    exact hdisj y (by simp) (e ▸ hposmem)
  refine ⟨list_splice_nonempty hnonempty fuel, ring_splice h hposlt hsrc hne hpf hnonempty, ?_⟩
  refine isList_splice hs hd hdisj (fun j => ?_)
  rw [nextOf_spliceArr h hposlt hsrc, hlast, hbefore, hfirst, hpos]

/-! ## Initialization -/

/-- The hook array `links_init` produces: every hook linked to itself. -/
def selfLinked (links : Array Link) : Prop :=
  ∀ j, j < links.size → nextOf links j = j ∧ prevOf links j = j

/-- An all-self-linked array is a ring structure in which every index is
an empty list. -/
theorem selfLinked_ring {links : Array Link} (hsz : links.size < 4294967296) (h : selfLinked links) :
    Ring links ∧ ∀ s, s < links.size → ListAt links s [] := by
  refine ⟨⟨hsz, ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩⟩, fun s hs => ?_⟩
  · rw [(h j hj).1]; exact hj
  · rw [(h j hj).2]; exact hj
  · rw [(h j hj).1, (h j hj).2]
  · rw [(h j hj).2, (h j hj).1]
  · exact isList_nil.mpr (h s hs).1

theorem links_init_loop (n : UInt32) :
    ∀ (k : Nat) (links : Array Link) (i : UInt32) (fuel : Nat),
      n.toNat = links.size → i.toNat ≤ n.toNat → n.toNat - i.toNat = k → k < fuel →
      (∀ j, j < i.toNat → nextOf links j = j ∧ prevOf links j = j) →
      ∃ links' i', links_init.loop1 links n i fuel = some (links', i') ∧
        links'.size = links.size ∧ selfLinked links' := by
  intro k
  induction k with
  | zero =>
    intro links i fuel hn hle hk hfuel hinv
    cases fuel with
    | zero => omega
    | succ fuel =>
      have hnot : ¬ i < n := by
        rw [UInt32.lt_iff_toNat_lt]
        omega
      refine ⟨links, i, by simp [links_init.loop1, hnot], rfl, fun j hj => hinv j (by omega)⟩
  | succ k ih =>
    intro links i fuel hn hle hk hfuel hinv
    cases fuel with
    | zero => omega
    | succ fuel =>
      have hlt : i < n := by
        rw [UInt32.lt_iff_toNat_lt]
        omega
      have hnlt := n.toNat_lt
      have hi1 : (i + 1).toNat = i.toNat + 1 := by
        rw [UInt32.toNat_add]
        simp
        omega
      obtain ⟨links', i', hrun, hsize, hself⟩ :=
        ih (links.setIfInBounds i.toNat ({ next := i, prev := i } : Link)) (i + 1) fuel
          (by simp [hn]) (by omega) (by omega) (by omega)
          (fun j hj => by
            rw [nextOf_set, prevOf_set]
            by_cases hji : i.toNat = j
            · subst hji
              have : i.toNat < links.size := by omega
              simp [this]
            · have := hinv j (by omega)
              simp [hji, this])
      refine ⟨links', i', ?_, by simpa using hsize, hself⟩
      simp [links_init.loop1, hlt, hrun]

/-- `links_init` puts every hook in the unlinked state: the result is a
ring structure in which every index is an empty list (and an unlinked
hook). -/
theorem links_init_spec (links : Array Link) (hsz : links.size < 4294967296) (fuel : Nat)
    (hfuel : links.size < fuel) :
    ∃ links', links_init links fuel = some ((), links') ∧ links'.size = links.size ∧
      Ring links' ∧ ∀ s, s < links.size → ListAt links' s [] := by
  have hn : links.size.toUInt32.toNat = links.size := by
    simp [Nat.toUInt32]
    omega
  obtain ⟨links', i', hrun, hsize, hself⟩ :=
    links_init_loop links.size.toUInt32 links.size links 0 fuel hn (by simp) (by simp [hn]) hfuel
      (fun j hj => by simp at hj)
  have hring := selfLinked_ring (by rw [hsize]; exact hsz) hself
  refine ⟨links', ?_, hsize, hring.1, fun s hs => hring.2 s (by rw [hsize]; exact hs)⟩
  simp [links_init, hrun]

/-! ## Safe mode -/

theorem size_toUInt32 {links : Array Link} (hsz : links.size < 4294967296) :
    links.size.toUInt32.toNat = links.size := by
  simp [Nat.toUInt32]
  omega

theorem ge_size {links : Array Link} (hsz : links.size < 4294967296) (x : UInt32) :
    x ≥ links.size.toUInt32 ↔ links.size ≤ x.toNat := by
  rw [ge_iff_le, UInt32.le_iff_toNat_le, size_toUInt32 hsz]

/-- A safe-mode insertion with an index out of range fails and leaves
every hook unchanged. -/
theorem list_try_insert_out_of_bounds {links : Array Link} (hsz : links.size < 4294967296)
    {pos i : UInt32} (after : Bool) (h : links.size ≤ pos.toNat ∨ links.size ≤ i.toNat) (fuel : Nat) :
    list_try_insert links pos i after fuel = some (.Err .OutOfBounds, links) := by
  have : pos ≥ links.size.toUInt32 ∨ i ≥ links.size.toUInt32 := by
    rw [ge_size hsz, ge_size hsz]
    exact h
  simp [list_try_insert, this]

/-- A safe-mode insertion of a hook that is already linked (or is the
position itself) fails and leaves every hook unchanged. -/
theorem list_try_insert_already_linked {links : Array Link} (hsz : links.size < 4294967296)
    {pos i : UInt32} (after : Bool) (hpos : pos.toNat < links.size) (hi : i.toNat < links.size)
    (h : i = pos ∨ nextOf links i.toNat ≠ i.toNat) (fuel : Nat) :
    list_try_insert links pos i after fuel = some (.Err .AlreadyLinked, links) := by
  have h1 : ¬ pos ≥ links.size.toUInt32 := by rw [ge_size hsz]; omega
  have h2 : ¬ i ≥ links.size.toUInt32 := by rw [ge_size hsz]; omega
  have h3 : i = pos ∨ (links.getD i.toNat default).next ≠ i := by
    rcases h with e | e
    · exact Or.inl e
    · exact Or.inr (toNat_ne e)
  unfold list_try_insert
  generalize (links.getD i.toNat default).next = nx at h3
  simp [h1, h2, h3]

/-- A safe-mode insertion of an unlinked in-range hook succeeds and is the
normal-mode insertion. -/
theorem list_try_insert_ok {links : Array Link} (hsz : links.size < 4294967296)
    {pos i : UInt32} (after : Bool) (hpos : pos.toNat < links.size) (hi : i.toNat < links.size)
    (hne : i ≠ pos) (hself : nextOf links i.toNat = i.toNat) (fuel : Nat) :
    list_try_insert links pos i after fuel =
      some (.Ok i, if after then insertAfterArr links pos i else insertBeforeArr links pos i) := by
  have h1 : ¬ pos ≥ links.size.toUInt32 := by rw [ge_size hsz]; omega
  have h2 : ¬ i ≥ links.size.toUInt32 := by rw [ge_size hsz]; omega
  have h3 : (links.getD i.toNat default).next = i := UInt32.toNat_inj.mp hself
  unfold list_try_insert
  rw [h3]
  cases after <;> simp [h1, h2, hne, list_insert_after_eq, list_insert_before_eq]

theorem list_try_push_front_eq (links : Array Link) (s i : UInt32) (fuel : Nat) :
    list_try_push_front links s i fuel = list_try_insert links s i true fuel := by
  unfold list_try_push_front
  cases list_try_insert links s i true fuel <;> rfl

theorem list_try_push_back_eq (links : Array Link) (s i : UInt32) (fuel : Nat) :
    list_try_push_back links s i fuel = list_try_insert links s i false fuel := by
  unfold list_try_push_back
  cases list_try_insert links s i false fuel <;> rfl

theorem list_try_insert_after_eq (links : Array Link) (pos i : UInt32) (fuel : Nat) :
    list_try_insert_after links pos i fuel = list_try_insert links pos i true fuel := by
  unfold list_try_insert_after
  cases list_try_insert links pos i true fuel <;> rfl

theorem list_try_insert_before_eq (links : Array Link) (pos i : UInt32) (fuel : Nat) :
    list_try_insert_before links pos i fuel = list_try_insert links pos i false fuel := by
  unfold list_try_insert_before
  cases list_try_insert links pos i false fuel <;> rfl

/-- Safe-mode erase: out of range fails unchanged. -/
theorem list_try_erase_out_of_bounds {links : Array Link} (hsz : links.size < 4294967296)
    {i : UInt32} (h : links.size ≤ i.toNat) (fuel : Nat) :
    list_try_erase links i fuel = some (.Err .OutOfBounds, links) := by
  have : i ≥ links.size.toUInt32 := by rw [ge_size hsz]; exact h
  simp [list_try_erase, this]

/-- Safe-mode erase of an unlinked hook fails unchanged. -/
theorem list_try_erase_not_linked {links : Array Link} (hsz : links.size < 4294967296)
    {i : UInt32} (hi : i.toNat < links.size) (hself : nextOf links i.toNat = i.toNat) (fuel : Nat) :
    list_try_erase links i fuel = some (.Err .NotLinked, links) := by
  have h1 : ¬ i ≥ links.size.toUInt32 := by rw [ge_size hsz]; omega
  have h3 : (links.getD i.toNat default).next = i := UInt32.toNat_inj.mp hself
  unfold list_try_erase
  rw [h3]
  simp [h1]

/-- Safe-mode erase of a linked hook succeeds and is `list_unlink`. -/
theorem list_try_erase_ok {links : Array Link} (hsz : links.size < 4294967296)
    {i : UInt32} (hi : i.toNat < links.size) (hlinked : nextOf links i.toNat ≠ i.toNat) (fuel : Nat) :
    list_try_erase links i fuel = some (.Ok i, unlinkArr links i) := by
  have h1 : ¬ i ≥ links.size.toUInt32 := by rw [ge_size hsz]; omega
  have h3 : (links.getD i.toNat default).next ≠ i := toNat_ne hlinked
  unfold list_try_erase
  generalize hnx : (links.getD i.toNat default).next = nx at h3
  simp [h1, h3, list_unlink_eq]

/-- Safe-mode pop_front: out of range fails unchanged. -/
theorem list_try_pop_front_out_of_bounds {links : Array Link} (hsz : links.size < 4294967296)
    {s : UInt32} (h : links.size ≤ s.toNat) (fuel : Nat) :
    list_try_pop_front links s fuel = some (.Err .OutOfBounds, links) := by
  have : s ≥ links.size.toUInt32 := by rw [ge_size hsz]; exact h
  simp [list_try_pop_front, this]

/-- Safe-mode pop_front of an empty list fails unchanged. -/
theorem list_try_pop_front_empty {links : Array Link} (hsz : links.size < 4294967296)
    {s : UInt32} (hs : s.toNat < links.size) (hl : ListAt links s.toNat []) (fuel : Nat) :
    list_try_pop_front links s fuel = some (.Err .Empty, links) := by
  have h1 : ¬ s ≥ links.size.toUInt32 := by rw [ge_size hsz]; omega
  have h3 : (links.getD s.toNat default).next = s := UInt32.toNat_inj.mp (isList_nil.mp hl)
  unfold list_try_pop_front
  rw [h3]
  simp [h1]

/-- Safe-mode pop_front of a non-empty list returns the first element and
leaves the tail. -/
theorem list_try_pop_front_ok {links : Array Link} (h : Ring links) {s : UInt32} {x : Nat}
    {xs : List Nat} (hs : s.toNat < links.size) (hl : ListAt links s.toNat (x :: xs)) (fuel : Nat) :
    ∃ f : UInt32, f.toNat = x ∧
      list_try_pop_front links s fuel = some (.Ok f, unlinkArr links f) ∧
      Ring (unlinkArr links f) ∧ ListAt (unlinkArr links f) s.toNat xs := by
  obtain ⟨f, hf, hrun, hring, hlist⟩ := list_pop_front_cons h hs hl fuel
  have hx : nextOf links s.toNat = x := hl.head
  have hfe : f = (links.getD s.toNat default).next := by
    apply UInt32.toNat_inj.mp
    rw [hf]
    exact hx.symm
  refine ⟨f, hf, ?_, hring, hlist⟩
  have h1 : ¬ s ≥ links.size.toUInt32 := by rw [ge_size h.size_lt]; omega
  have hne : (links.getD s.toNat default).next ≠ s := by
    apply toNat_ne
    show nextOf links s.toNat ≠ s.toNat
    rw [hx]
    intro e
    exact hl.fresh (by simp [e])
  subst hfe
  unfold list_try_pop_front
  generalize (links.getD s.toNat default).next = nx at hne
  simp [h1, hne, list_unlink_eq]

/-- Safe-mode pop_back: out of range fails unchanged. -/
theorem list_try_pop_back_out_of_bounds {links : Array Link} (hsz : links.size < 4294967296)
    {s : UInt32} (h : links.size ≤ s.toNat) (fuel : Nat) :
    list_try_pop_back links s fuel = some (.Err .OutOfBounds, links) := by
  have : s ≥ links.size.toUInt32 := by rw [ge_size hsz]; exact h
  simp [list_try_pop_back, this]

/-- Safe-mode pop_back of an empty list fails unchanged. -/
theorem list_try_pop_back_empty {links : Array Link} (h : Ring links)
    {s : UInt32} (hs : s.toNat < links.size) (hl : ListAt links s.toNat []) (fuel : Nat) :
    list_try_pop_back links s fuel = some (.Err .Empty, links) := by
  have h1 : ¬ s ≥ links.size.toUInt32 := by rw [ge_size h.size_lt]; omega
  have hx : prevOf links s.toNat = s.toNat := h.wf.self_prev hs (isList_nil.mp hl)
  have h3 : (links.getD s.toNat default).prev = s := UInt32.toNat_inj.mp hx
  unfold list_try_pop_back
  rw [h3]
  simp [h1]

/-! ## Decided on the extraction: the loops

`list_reverse`, `list_sort` and `list_merge` are proved for every list in
`IntrusiveListLoops.lean`, `IntrusiveListSortLoops.lean` and
`IntrusiveListMerge.lean`. These theorems, which predate those proofs,
evaluate the extracted functions (`native_decide`;
the trust boundary includes Lean's native evaluator) on every list that is
a permutation of up to five elements, under every assignment of three key
values, and compare with the abstract operation: reverse is `List.reverse`,
sort is the stable insertion sort, merge of two sorted lists is the stable
sort of their concatenation; each result passes `list_validate`. -/

namespace Decided

def fuel : Nat := 100000

def insertAll {α : Type} (x : α) : List α → List (List α)
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: (insertAll x ys).map (y :: ·)

def perms {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (perms xs).flatMap (insertAll x)

def range32 (n : Nat) : List UInt32 := (List.range n).map (·.toUInt32)

/-- Every assignment of a key in {0, 1, 2} to `n` elements. -/
def keyings : Nat → List (Array UInt64)
  | 0 => [#[]]
  | n + 1 => (keyings n).flatMap fun a => [a.push 0, a.push 1, a.push 2]

def pushAll (links : Array Link) (s : UInt32) (xs : List UInt32) : Option (Array Link) :=
  xs.foldlM (fun (links : Array Link) x => do
    let (_, links) ← list_push_back links s x fuel
    pure links) links

def fresh : Option (Array Link) := do
  let (_, links) ← links_init (Array.replicate 8 default) fuel
  pure links

def walk (links : Array Link) (s : UInt32) : Nat → UInt32 → List UInt32 → Option (List UInt32)
  | 0, _, _ => none
  | n + 1, i, acc =>
    if i == s then some acc.reverse
    else do
      let (next, _) ← list_next links i fuel
      walk links s n next (i :: acc)

def toList (links : Array Link) (s : UInt32) : Option (List UInt32) := do
  let (first, _) ← list_next links s fuel
  walk links s 64 first []

/-- Stable insertion sort by key: the abstract sort. -/
def stableSort (keys : Array UInt64) (xs : List UInt32) : List UInt32 :=
  xs.foldl (fun (acc : List UInt32) x =>
    acc.takeWhile (fun y => decide (keys.getD y.toNat 0 ≤ keys.getD x.toNat 0)) ++
      x :: acc.dropWhile (fun y => decide (keys.getD y.toNat 0 ≤ keys.getD x.toNat 0))) []

def checkReverse (xs : List UInt32) : Bool :=
  (do
    let links ← fresh
    let links ← pushAll links 7 xs
    let (_, links) ← list_reverse links 7 fuel
    let (ok, _) ← list_validate links 7 fuel
    let out ← toList links 7
    pure (ok && out == xs.reverse)).getD false

def checkSort (keys : Array UInt64) (xs : List UInt32) : Bool :=
  (do
    let links ← fresh
    let links ← pushAll links 7 xs
    let (_, links) ← list_sort links keys 7 fuel
    let (ok, _) ← list_validate links 7 fuel
    let (sorted, _) ← list_is_sorted links keys 7 fuel
    let out ← toList links 7
    pure (ok && sorted && out == stableSort keys xs)).getD false

def checkMerge (keys : Array UInt64) (xs : List UInt32) (k : Nat) : Bool :=
  (do
    let a := stableSort keys (xs.take k)
    let b := stableSort keys (xs.drop k)
    let links ← fresh
    let links ← pushAll links 6 a
    let links ← pushAll links 7 b
    let (_, links) ← list_merge links keys 6 7 fuel
    let (ok1, _) ← list_validate links 6 fuel
    let (ok2, _) ← list_validate links 7 fuel
    let out ← toList links 6
    let rest ← toList links 7
    pure (ok1 && ok2 && rest == [] && out == stableSort keys (a ++ b))).getD false

theorem list_reverse_is_reverse :
    (List.range 6).all (fun n => (perms (range32 n)).all checkReverse) = true := by native_decide

theorem list_sort_is_stable_sort :
    (List.range 6).all (fun n => (keyings 6).all fun keys => (perms (range32 n)).all (checkSort keys)) = true := by
  native_decide

theorem list_merge_is_stable_merge :
    (List.range 6).all (fun n => (keyings 6).all fun keys =>
      (perms (range32 n)).all fun xs => (List.range (n + 1)).all (checkMerge keys xs)) = true := by
  native_decide

end Decided

end Oak.Stdlib.Intrusive
