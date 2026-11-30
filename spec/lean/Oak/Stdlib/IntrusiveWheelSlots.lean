import Oak.Stdlib.IntrusiveListLaws
import Oak.Stdlib.IntrusiveListLoops

/-!
# Oak.Stdlib.IntrusiveWheelSlots — a family of lists in one hook array

The timer wheel of `stdlib/intrusive_hash.oak` is 257 lists (and the
caller's `expired` list) threaded through one `Link` array. This module is
the structural layer under it, over the ring model of
`Oak.Stdlib.IntrusiveListLaws`:

`Lists links sen m S`: the hook array is a `Ring`; for each `k < m` the
list with sentinel `sen k` denotes the sequence `S k` (`ListAt`); the
sentinels are in range and distinct; and no element of any of the lists
is one of the sentinels. The lists are then pairwise disjoint
(`Lists.disj`, `Lists.sep`): two lists that share a hook are the same
ring, so the sentinel of one would be an element of the other.

The three list operations the wheel is made of, each with its frame over
the whole family:

* `Lists.remove`: `list_unlink` of an element removes it from its list and
  leaves the hook self-linked.
* `Lists.unlink_frame`: `list_unlink` of a hook that is neither a sentinel
  nor an element changes no list.
* `Lists.push_back`: `list_insert_before` a sentinel appends a self-linked
  hook that is not a sentinel to that list.
* `Lists.splice`: `list_splice` of one list of the family before the
  sentinel of another appends the first to the second and empties it.
-/

namespace Oak.Stdlib.Intrusive.TimerWheel

open Oak.Stdlib.IntrusiveRing
open Oak.Stdlib.Intrusive
open Oak.Stdlib.Intrusive.ListLoops

/-- Replace the sequence of list `k`. -/
def upd (S : Nat → List Nat) (k : Nat) (l : List Nat) : Nat → List Nat :=
  fun j => if j = k then l else S j

theorem upd_same (S : Nat → List Nat) (k : Nat) (l : List Nat) : upd S k l k = l := by
  simp [upd]

theorem upd_other (S : Nat → List Nat) {k j : Nat} (l : List Nat) (h : j ≠ k) :
    upd S k l j = S j := by
  simp [upd, h]

/-- `m` lists in one hook array: list `k` has sentinel `sen k` and denotes
`S k`. -/
structure Lists (links : Array Link) (sen : Nat → Nat) (m : Nat) (S : Nat → List Nat) : Prop where
  ring : Ring links
  lt : ∀ k, k < m → sen k < links.size
  inj : ∀ k k', k < m → k' < m → sen k = sen k' → k = k'
  lists : ∀ k, k < m → ListAt links (sen k) (S k)
  nosent : ∀ k, k < m → ∀ t, t ∈ S k → ∀ j, j < m → t ≠ sen j

variable {links : Array Link} {sen : Nat → Nat} {m : Nat} {S : Nat → List Nat}

/-- A sub-family, with the sentinels and sequences given up to pointwise
equality. -/
theorem Lists.sub (h : Lists links sen m S) {sen' : Nat → Nat} {m' : Nat} {S' : Nat → List Nat}
    (hm : m' ≤ m) (hsen : ∀ k, k < m' → sen' k = sen k) (hS : ∀ k, k < m' → S' k = S k) :
    Lists links sen' m' S' where
  ring := h.ring
  lt := fun k hk => by rw [hsen k hk]; exact h.lt k (by omega)
  inj := fun k k' hk hk' e => by
    rw [hsen k hk, hsen k' hk'] at e
    exact h.inj k k' (by omega) (by omega) e
  lists := fun k hk => by rw [hsen k hk, hS k hk]; exact h.lists k (by omega)
  nosent := fun k hk t ht j hj => by
    rw [hS k hk] at ht
    rw [hsen j hj]
    exact h.nosent k (by omega) t ht j (by omega)

theorem Lists.congr (h : Lists links sen m S) {S' : Nat → List Nat}
    (hS : ∀ k, k < m → S' k = S k) : Lists links sen m S' :=
  h.sub (Nat.le_refl m) (fun _ _ => rfl) hS

/-- Every element is in range. -/
theorem Lists.mem_lt (h : Lists links sen m S) {k : Nat} (hk : k < m) {t : Nat} (ht : t ∈ S k) :
    t < links.size :=
  (h.lists k hk).lt h.ring (h.lt k hk) t (List.mem_cons_of_mem _ ht)

/-- A list is shorter than the hook array. -/
theorem Lists.length_lt (h : Lists links sen m S) {k : Nat} (hk : k < m) :
    (S k).length < links.size := by
  have := length_le_of_bounded links.size (sen k :: S k) (IsList.nodup_cons (h.lists k hk))
    ((h.lists k hk).lt h.ring (h.lt k hk))
  simp only [List.length_cons] at this
  omega

/-- Distinct lists of the family share no element. -/
theorem Lists.disj (h : Lists links sen m S) {k k' : Nat} (hk : k < m) (hk' : k' < m)
    (hne : k ≠ k') {t : Nat} (ht : t ∈ S k) : t ∉ S k' := by
  intro ht'
  have hR : ∀ x, x ∈ sen k' :: S k' → nextOf links x ∈ sen k' :: S k' :=
    fun x hx => (h.lists k' hk').next_mem hx
  have hmem := IsList.sentinel_mem (h.lists k hk) hR (x := t) (List.mem_cons_of_mem _ ht)
    (List.mem_cons_of_mem _ ht')
  rcases List.mem_cons.mp hmem with e | e
  · exact hne (h.inj k k' hk hk' e)
  · exact h.nosent k' hk' _ e k hk rfl

/-- Distinct lists of the family share no hook, sentinels included. -/
theorem Lists.sep (h : Lists links sen m S) {k k' : Nat} (hk : k < m) (hk' : k' < m)
    (hne : k ≠ k') {x : Nat} (hx : x ∈ sen k :: S k) : x ∉ sen k' :: S k' := by
  intro hx'
  rcases List.mem_cons.mp hx with e | e
  · rcases List.mem_cons.mp hx' with e' | e'
    · exact hne (h.inj k k' hk hk' (e ▸ e'))
    · exact h.nosent k' hk' x e' k hk e
  · rcases List.mem_cons.mp hx' with e' | e'
    · exact h.nosent k hk x e k' hk' e'
    · exact h.disj hk hk' hne e e'

/-- The hook before a sentinel is the last element of its list (or the
sentinel). -/
theorem Lists.prev_sen (h : Lists links sen m S) {k : Nat} (hk : k < m) :
    prevOf links (sen k) = lastOf (sen k) (S k) := by
  have hlast : lastOf (sen k) (S k) < links.size :=
    (h.lists k hk).lt h.ring (h.lt k hk) _ (lastOf_mem_cons _ _)
  have := h.ring.wf.pn _ hlast
  rw [(h.lists k hk).close] at this
  exact this

theorem Lists.prev_sen_mem (h : Lists links sen m S) {k : Nat} (hk : k < m) :
    prevOf links (sen k) ∈ sen k :: S k := by
  rw [h.prev_sen hk]
  exact lastOf_mem_cons _ _

/-- `list_unlink` of an element removes it from its list, leaves every
other list alone, and leaves the hook self-linked. -/
theorem Lists.remove (h : Lists links sen m S) {k : Nat} (hk : k < m) {i : UInt32}
    {l1 l2 : List Nat} (e : S k = l1 ++ i.toNat :: l2) :
    Lists (unlinkArr links i) sen m (upd S k (l1 ++ l2)) ∧
      nextOf (unlinkArr links i) i.toNat = i.toNat := by
  have hl := h.lists k hk
  rw [e] at hl
  have himem : i.toNat ∈ S k := by rw [e]; simp
  have hi : i.toNat < links.size := h.mem_lt hk himem
  refine ⟨⟨ring_unlink h.ring hi, fun j hj => by rw [unlinkArr_size]; exact h.lt j hj, h.inj,
    fun j hj => ?_, fun j hj t ht => ?_⟩, (unlink_unlinked h.ring hi).1⟩
  · by_cases c : j = k
    · subst c
      rw [upd_same]
      exact unlink_refines h.ring (h.lt j hj) hl
    · rw [upd_other S _ c]
      exact unlink_frame h.ring hi (h.lists j hj)
        (h.sep hk hj (Ne.symm c) (List.mem_cons_of_mem _ himem))
  · by_cases c : j = k
    · subst c
      rw [upd_same] at ht
      apply h.nosent j hj
      rw [e]
      rcases List.mem_append.mp ht with a | a
      · exact List.mem_append_left _ a
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ a)
    · rw [upd_other S _ c] at ht
      exact h.nosent j hj t ht

/-- `list_unlink` of a hook that is neither a sentinel nor an element of
any list of the family changes no list. -/
theorem Lists.unlink_frame (h : Lists links sen m S) {i : UInt32} (hi : i.toNat < links.size)
    (hs : ∀ j, j < m → i.toNat ≠ sen j) (hn : ∀ j, j < m → i.toNat ∉ S j) :
    Lists (unlinkArr links i) sen m S where
  ring := ring_unlink h.ring hi
  lt := fun j hj => by rw [unlinkArr_size]; exact h.lt j hj
  inj := h.inj
  lists := fun j hj => Oak.Stdlib.Intrusive.unlink_frame h.ring hi (h.lists j hj) (by
    intro hm
    rcases List.mem_cons.mp hm with e | e
    · exact hs j hj e
    · exact hn j hj e)
  nosent := h.nosent

/-- `list_insert_before` the sentinel of list `k` appends a self-linked
hook that is not a sentinel, and leaves every other list alone. -/
theorem Lists.push_back (h : Lists links sen m S) {k : Nat} (hk : k < m) {p i : UInt32}
    (hp : p.toNat = sen k) (hi : i.toNat < links.size)
    (hself : nextOf links i.toNat = i.toNat) (hs : ∀ j, j < m → i.toNat ≠ sen j) :
    Lists (insertBeforeArr links p i) sen m (upd S k (S k ++ [i.toNat])) := by
  have hpk : p.toNat < links.size := by rw [hp]; exact h.lt k hk
  have hl : ListAt links p.toNat (S k) := by rw [hp]; exact h.lists k hk
  obtain ⟨_, hring, hl'⟩ := list_push_back_refines h.ring hpk hi hl hself
    (by rw [hp]; exact hs k hk) 0
  have hins := insertedAfter_before h.ring hpk hi
  refine ⟨hring, fun j hj => by rw [hins.size]; exact h.lt j hj, h.inj, fun j hj => ?_,
    fun j hj t ht => ?_⟩
  · by_cases c : j = k
    · subst c
      rw [upd_same, ← hp]
      exact hl'
    · rw [upd_other S _ c]
      refine hins.frame (h.lists j hj) ?_ ?_
      · rw [hp]
        exact h.sep hk hj (Ne.symm c) (h.prev_sen_mem hk)
      · intro hm
        rcases List.mem_cons.mp hm with e | e
        · exact hs j hj e
        · exact (h.lists j hj).not_mem_of_self hself (hs j hj) e
  · by_cases c : j = k
    · subst c
      rw [upd_same] at ht
      rcases List.mem_append.mp ht with a | a
      · exact h.nosent j hj t a
      · have : t = i.toNat := by simpa using a
        rw [this]
        exact hs
    · rw [upd_other S _ c] at ht
      exact h.nosent j hj t ht

/-- `list_splice` of list `k` before the sentinel of list `k'` appends
`S k` to `S k'`, empties list `k`, and leaves every other list alone. -/
theorem Lists.splice (h : Lists links sen m S) {k k' : Nat} (hk : k < m) (hk' : k' < m)
    (hne : k ≠ k') {p src : UInt32} (hp : p.toNat = sen k') (hsrc : src.toNat = sen k)
    (fuel : Nat) :
    ∃ links', list_splice links p src fuel = some ((), links') ∧ links'.size = links.size ∧
      Lists links' sen m (upd (upd S k []) k' (S k' ++ S k)) := by
  have hsrclt : src.toNat < links.size := by rw [hsrc]; exact h.lt k hk
  have hplt : p.toNat < links.size := by rw [hp]; exact h.lt k' hk'
  cases hS : S k with
  | nil =>
    have hl := h.lists k hk
    rw [hS] at hl
    have he : nextOf links src.toNat = src.toNat := by rw [hsrc]; exact isList_nil.mp hl
    refine ⟨links, list_splice_empty he fuel, rfl, h.congr (fun j hj => ?_)⟩
    by_cases c1 : j = k'
    · subst c1
      rw [upd_same]
      simp
    · rw [upd_other _ _ c1]
      by_cases c2 : j = k
      · subst c2
        rw [upd_same, hS]
      · rw [upd_other _ _ c2]
  | cons y ys =>
    have hs : ListAt links src.toNat (y :: ys) := by rw [hsrc, ← hS]; exact h.lists k hk
    have hd : ListAt links (sen k') (S k' ++ []) := by simpa using h.lists k' hk'
    have hpos : nextOf links (lastOf (sen k') (S k')) = p.toNat := by
      rw [hp]
      exact (h.lists k' hk').close
    have hdisj : ∀ x, x ∈ src.toNat :: y :: ys → x ∉ sen k' :: (S k' ++ []) := by
      intro x hx
      rw [hsrc, ← hS] at hx
      simpa using h.sep hk hk' hne hx
    obtain ⟨e, hring, hdst, hsrc'⟩ := list_splice_refines h.ring hsrclt (h.lt k' hk') hs hd hpos
      hdisj fuel
    refine ⟨spliceArr links p src, e, spliceArr_size _ _ _, ⟨hring,
      fun j hj => by rw [spliceArr_size]; exact h.lt j hj, h.inj, fun j hj => ?_,
      fun j hj t ht => ?_⟩⟩
    · by_cases c1 : j = k'
      · subst c1
        rw [upd_same]
        simpa using hdst
      · rw [upd_other _ _ c1]
        by_cases c2 : j = k
        · subst c2
          rw [upd_same, ← hsrc]
          exact hsrc'
        · rw [upd_other _ _ c2]
          refine isList_frame (fun x hx => ?_) (h.lists j hj)
          rw [nextOf_spliceArr h.ring hplt hsrclt]
          have h1 : x ≠ src.toNat := by
            intro e1
            rw [hsrc] at e1
            exact h.sep hj hk c2 hx (e1 ▸ List.mem_cons_self)
          have h2 : x ≠ prevOf links src.toNat := by
            intro e1
            rw [hsrc] at e1
            exact h.sep hj hk c2 hx (e1 ▸ h.prev_sen_mem hk)
          have h3 : x ≠ prevOf links p.toNat := by
            intro e1
            rw [hp] at e1
            exact h.sep hj hk' c1 hx (e1 ▸ h.prev_sen_mem hk')
          simp [h1, h2, h3]
    · by_cases c1 : j = k'
      · subst c1
        rw [upd_same] at ht
        rcases List.mem_append.mp ht with a | a
        · exact h.nosent j hj t a
        · exact h.nosent k hk t (by rw [hS]; exact a)
      · rw [upd_other _ _ c1] at ht
        by_cases c2 : j = k
        · subst c2
          rw [upd_same] at ht
          simp at ht
        · rw [upd_other _ _ c2] at ht
          exact h.nosent j hj t ht

end Oak.Stdlib.Intrusive.TimerWheel
