import Oak.Stdlib.IntrusiveHashWalk

/-!
# Oak.Stdlib.IntrusiveForward — the singly linked list and the FIFO queue refine sequences

Universal theorems about `forward_*` and `queue_*` of
`stdlib/intrusive_list.oak`, on the extraction.

## The models

`Fn next i` reads link `i` as a number. `Seg nx m t x xs`: following `nx`
from `x` spells the hooks `xs`, each below `m`, and then reaches `t`.

- `FList next s xs`, the circular list with sentinel `s`: the links from
  `s` spell `s :: xs` and return to `s`, and `s :: xs` has no repetition.
  The sequence is `xs`.
- `QList q next xs`, the queue: the links from the cached head spell `xs`
  and end in `NIL`, `xs` has no repetition, and the cached tail is the last
  hook of `xs` (`NIL` when `xs` is empty). The sequence is `xs`, oldest
  first.

## What is proved

- `forward_init_spec` (the empty list), `forward_insert_after_spec` (a
  hook in range and not in the list goes directly after `pos`, which is the
  sentinel or an element), `forward_push_front_spec`,
  `forward_erase_after_spec` (the hook after `pos` leaves the list, is
  returned and is reset to unlinked; `NIL` and no change when `pos` is
  last), `forward_pop_front_spec`.
- `queue_init_spec`, `queue_push_back_spec` (the sequence gains the hook
  at the end), `queue_push_front_spec` (at the front),
  `queue_pop_front_spec` (the first hook is returned, removed and reset to
  unlinked; `NIL` and no change when empty), `queue_front_spec`. Elements
  therefore leave in the order `queue_push_back` added them.

- Witnesses, evaluated by the kernel, that the preconditions are needed
  and not checked: `insert_after_member_drops`, `erase_after_foreign_pos`,
  `push_back_member_drops`.

## Not proved

`forward_reverse`, `forward_splice_after`, `forward_validate`,
`queue_append`, `queue_validate` and the safe-mode forms.
`forward_size`, `forward_previous`, `forward_erase` and `queue_size` are in
`Oak.Stdlib.IntrusiveForwardWalk`.
-/

namespace Oak.Stdlib.Intrusive.Forward

open Oak.Stdlib.Intrusive
open Oak.Stdlib.Intrusive.Heap (upd upd_apply)
open Oak.Stdlib.Intrusive.HashSet (NILn nil_iff getD_set)

/-! ## Reads -/

/-- Link `i` as a number. -/
def Fn (next : Array UInt32) (i : Nat) : Nat := (next.getD i 0).toNat

theorem Fn_set {next : Array UInt32} {k : Nat} (hk : k < next.size) (v : UInt32) :
    Fn (next.setIfInBounds k v) = upd (Fn next) k v.toNat := by
  funext j
  unfold Fn
  rw [getD_set _ _ _ _ hk]
  by_cases h : j = k
  · subst h; simp
  · simp [h]

/-- Cached head and tail of the queue header. -/
def Qh (q : Array Queue) : Nat := (q.getD 0 (default : Queue)).head.toNat

def Qt (q : Array Queue) : Nat := (q.getD 0 (default : Queue)).tail.toNat

theorem Qh_set_head {q : Array Queue} (hq : 0 < q.size) (v : UInt32) :
    Qh (q.setIfInBounds 0 { (q.getD 0 (default : Queue)) with head := v }) = v.toNat := by
  unfold Qh
  rw [getD_set _ _ _ _ hq]
  simp

theorem Qt_set_head {q : Array Queue} (hq : 0 < q.size) (v : UInt32) :
    Qt (q.setIfInBounds 0 { (q.getD 0 (default : Queue)) with head := v }) = Qt q := by
  unfold Qt
  rw [getD_set _ _ _ _ hq]
  simp

theorem Qh_set_tail {q : Array Queue} (hq : 0 < q.size) (v : UInt32) :
    Qh (q.setIfInBounds 0 { (q.getD 0 (default : Queue)) with tail := v }) = Qh q := by
  unfold Qh
  rw [getD_set _ _ _ _ hq]
  simp

theorem Qt_set_tail {q : Array Queue} (hq : 0 < q.size) (v : UInt32) :
    Qt (q.setIfInBounds 0 { (q.getD 0 (default : Queue)) with tail := v }) = v.toNat := by
  unfold Qt
  rw [getD_set _ _ _ _ hq]
  simp

/-! ## Segments of links -/

/-- Following `nx` from `x` spells `xs`, every hook below `m`, and then
reaches `t`. -/
def Seg (nx : Nat → Nat) (m t : Nat) : Nat → List Nat → Prop
  | x, [] => x = t
  | x, y :: ys => x = y ∧ y < m ∧ Seg nx m t (nx y) ys

theorem Seg.lt {nx : Nat → Nat} {m t : Nat} : ∀ {xs : List Nat} {x : Nat},
    Seg nx m t x xs → ∀ y ∈ xs, y < m := by
  intro xs
  induction xs with
  | nil => intro _ _ y hy; cases hy
  | cons z zs ih =>
    intro x h y hy
    obtain ⟨_, hz, ht⟩ := h
    rcases List.mem_cons.mp hy with e | e
    · rw [e]; exact hz
    · exact ih ht y e

theorem Seg.congr {nx nx' : Nat → Nat} {m t : Nat} : ∀ {xs : List Nat} {x : Nat},
    (∀ y ∈ xs, nx' y = nx y) → Seg nx m t x xs → Seg nx' m t x xs := by
  intro xs
  induction xs with
  | nil => intro _ _ h; exact h
  | cons z zs ih =>
    intro x hc h
    obtain ⟨hx, hz, ht⟩ := h
    refine ⟨hx, hz, ?_⟩
    rw [hc z (by simp)]
    exact ih (fun y hy => hc y (by simp [hy])) ht

/-- The part of a segment after a hook starts at its link. -/
theorem Seg.suffix {nx : Nat → Nat} {m t p : Nat} {post : List Nat} :
    ∀ {pre : List Nat} {x : Nat}, Seg nx m t x (pre ++ p :: post) → Seg nx m t (nx p) post := by
  intro pre
  induction pre with
  | nil => intro x h; exact h.2.2
  | cons y ys ih => intro x h; exact ih h.2.2

/-- Linking `i` directly after `p`, on the link function. -/
theorem seg_insert {nx : Nat → Nat} {m t i p : Nat} {post : List Nat} (hi : i < m) :
    ∀ (pre : List Nat) (x : Nat), Seg nx m t x (pre ++ p :: post) →
    (pre ++ p :: post).Nodup → i ∉ pre ++ p :: post →
    Seg (upd (upd nx i (nx p)) p i) m t x (pre ++ p :: i :: post) := by
  intro pre
  induction pre with
  | nil =>
    intro x h nd hni
    simp only [List.nil_append] at h nd hni ⊢
    obtain ⟨hx, hp, ht⟩ := h
    have ndc := List.nodup_cons.mp nd
    have hip : i ≠ p := fun c => hni (by rw [c]; simp)
    refine ⟨hx, hp, ?_⟩
    have e1 : upd (upd nx i (nx p)) p i p = i := by simp
    rw [e1]
    refine ⟨rfl, hi, ?_⟩
    have e2 : upd (upd nx i (nx p)) p i i = nx p := by simp [hip]
    rw [e2]
    refine Seg.congr ?_ ht
    intro y hy
    have hyp : y ≠ p := fun c => ndc.1 (by rw [← c]; exact hy)
    have hyi : y ≠ i := fun c => hni (by rw [← c]; simp [hy])
    simp [hyp, hyi]
  | cons y ys ih =>
    intro x h nd hni
    simp only [List.cons_append] at h nd hni ⊢
    obtain ⟨hx, hy, ht⟩ := h
    have ndc := List.nodup_cons.mp nd
    have hyp : y ≠ p := fun c => ndc.1 (by rw [c]; simp)
    have hyi : y ≠ i := fun c => hni (by rw [← c]; simp)
    refine ⟨hx, hy, ?_⟩
    have e : upd (upd nx i (nx p)) p i y = nx y := by simp [hyp, hyi]
    rw [e]
    exact ih (nx y) ht ndc.2 (fun c => hni (by simp [c]))

/-- Unlinking the hook `v` after `p`, on the link function. -/
theorem seg_erase {nx : Nat → Nat} {m t p v : Nat} {post : List Nat} :
    ∀ (pre : List Nat) (x : Nat), Seg nx m t x (pre ++ p :: v :: post) →
    (pre ++ p :: v :: post).Nodup →
    Seg (upd (upd nx p (nx v)) v v) m t x (pre ++ p :: post) := by
  intro pre
  induction pre with
  | nil =>
    intro x h nd
    simp only [List.nil_append] at h nd ⊢
    obtain ⟨hx, hp, _, _, ht⟩ := h
    have ndc := List.nodup_cons.mp nd
    have ndv := List.nodup_cons.mp ndc.2
    have hpv : p ≠ v := fun c => ndc.1 (by rw [c]; simp)
    refine ⟨hx, hp, ?_⟩
    have e1 : upd (upd nx p (nx v)) v v p = nx v := by simp [hpv]
    rw [e1]
    refine Seg.congr ?_ ht
    intro y hy
    have hyv : y ≠ v := fun c => ndv.1 (by rw [← c]; exact hy)
    have hyp : y ≠ p := fun c => ndc.1 (by rw [← c]; simp [hy])
    simp [hyv, hyp]
  | cons y ys ih =>
    intro x h nd
    simp only [List.cons_append] at h nd ⊢
    obtain ⟨hx, hy, ht⟩ := h
    have ndc := List.nodup_cons.mp nd
    have hyp : y ≠ p := fun c => ndc.1 (by rw [c]; simp)
    have hyv : y ≠ v := fun c => ndc.1 (by rw [c]; simp)
    refine ⟨hx, hy, ?_⟩
    have e : upd (upd nx p (nx v)) v v y = nx y := by simp [hyp, hyv]
    rw [e]
    exact ih (nx y) ht ndc.2

theorem nodup_ins {pre post : List Nat} {p i : Nat} (nd : (pre ++ p :: post).Nodup)
    (hi : i ∉ pre ++ p :: post) : (pre ++ p :: i :: post).Nodup := by
  have hp : (pre ++ p :: i :: post).Perm (i :: (pre ++ p :: post)) := by
    have := List.perm_middle (a := i) (l₁ := pre ++ [p]) (l₂ := post)
    simpa using this
  exact hp.nodup_iff.mpr (List.nodup_cons.mpr ⟨hi, nd⟩)

theorem nodup_del {pre post : List Nat} {p v : Nat} (nd : (pre ++ p :: v :: post).Nodup) :
    (pre ++ p :: post).Nodup := by
  have hp : (pre ++ p :: v :: post).Perm (v :: (pre ++ p :: post)) := by
    have := List.perm_middle (a := v) (l₁ := pre ++ [p]) (l₂ := post)
    simpa using this
  exact (List.nodup_cons.mp (hp.nodup_iff.mp nd)).2

/-- A list with a given head, split at a position, keeps its head when the
part after the position changes. -/
theorem cons_shape {s : Nat} {xs pre : List Nat} {p : Nat} {post : List Nat}
    (h : s :: xs = pre ++ p :: post) (post' : List Nat) :
    ∃ xs', s :: xs' = pre ++ p :: post' := by
  cases pre with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at h
    exact ⟨post', by rw [h.1]; rfl⟩
  | cons a pre' =>
    simp only [List.cons_append, List.cons.injEq] at h
    exact ⟨pre' ++ p :: post', by rw [h.1]; rfl⟩

/-! ## The singly linked list -/

/-- The circular singly linked list with sentinel `s` holds the sequence
`xs`. -/
structure FList (next : Array UInt32) (s : Nat) (xs : List Nat) : Prop where
  nsz : next.size < 4294967296
  seg : Seg (Fn next) next.size s s (s :: xs)
  nodup : (s :: xs).Nodup

/-- `forward_init` of a hook in range gives the empty list. -/
theorem forward_init_spec {next : Array UInt32} {s : UInt32} (hn : next.size < 4294967296)
    (hs : s.toNat < next.size) (fuel : Nat) :
    ∃ next', forward_init next s fuel = some ((), next') ∧ FList next' s.toNat [] ∧
      next'.size = next.size ∧ ∀ j, j ≠ s.toNat → Fn next' j = Fn next j := by
  refine ⟨_, rfl, ⟨by simpa using hn, ?_, by simp⟩, by simp, ?_⟩
  · rw [Fn_set hs, Array.size_setIfInBounds]
    exact ⟨rfl, hs, by simp [Seg]⟩
  · intro j hj
    rw [Fn_set hs]
    simp [hj]

/-- `forward_insert_after` of a hook that is in range and not in the list,
after `pos` (the sentinel or an element): the hook follows `pos` in the
sequence; no other link than those of `pos` and the hook changes. -/
theorem forward_insert_after_spec {next : Array UInt32} {s : Nat} {xs pre post : List Nat}
    {pos i : UInt32} (h : FList next s xs) (hpos : s :: xs = pre ++ pos.toNat :: post)
    (hi : i.toNat < next.size) (hnew : i.toNat ∉ s :: xs) (fuel : Nat) :
    ∃ next' xs', forward_insert_after next pos i fuel = some ((), next') ∧
      s :: xs' = pre ++ pos.toNat :: i.toNat :: post ∧ FList next' s xs' ∧
      next'.size = next.size ∧
      ∀ j, j ≠ i.toNat → j ≠ pos.toNat → Fn next' j = Fn next j := by
  have sg := h.seg
  have nd := h.nodup
  rw [hpos] at sg nd hnew
  have hposm : pos.toNat < next.size := sg.lt _ (by simp)
  have e : Fn ((next.setIfInBounds i.toNat (next.getD pos.toNat (0 : UInt32))).setIfInBounds
      pos.toNat i) = upd (upd (Fn next) i.toNat (Fn next pos.toNat)) pos.toNat i.toNat := by
    rw [Fn_set (by rw [Array.size_setIfInBounds]; exact hposm), Fn_set hi]
    rfl
  obtain ⟨xs', hxs'⟩ := cons_shape hpos (i.toNat :: post)
  refine ⟨_, xs', rfl, hxs', ⟨by simpa using h.nsz, ?_, ?_⟩, by simp, ?_⟩
  · rw [hxs', e, Array.size_setIfInBounds, Array.size_setIfInBounds]
    exact seg_insert hi pre s sg nd hnew
  · rw [hxs']
    exact nodup_ins nd hnew
  · intro j h1 h2
    rw [e]
    simp [h1, h2]

/-- `forward_push_front`: the hook becomes the first element. -/
theorem forward_push_front_spec {next : Array UInt32} {s i : UInt32} {xs : List Nat}
    (h : FList next s.toNat xs) (hi : i.toNat < next.size) (hnew : i.toNat ∉ s.toNat :: xs)
    (fuel : Nat) :
    ∃ next', forward_push_front next s i fuel = some ((), next') ∧
      FList next' s.toNat (i.toNat :: xs) ∧ next'.size = next.size ∧
      ∀ j, j ≠ i.toNat → j ≠ s.toNat → Fn next' j = Fn next j := by
  obtain ⟨next', xs', e, hxs, fl, sz, fr⟩ := forward_insert_after_spec (pre := []) (post := xs) h
    rfl hi hnew fuel
  simp only [List.nil_append, List.cons.injEq, true_and] at hxs
  rw [hxs] at fl
  unfold forward_push_front
  simp only [e, bind, Option.bind]
  exact ⟨next', rfl, fl, sz, fr⟩

/-- `forward_erase_after` at `pos` (the sentinel or an element): when `pos`
is last, `NIL` and no change; otherwise the hook after `pos` is returned,
leaves the sequence and is reset to unlinked. -/
theorem forward_erase_after_spec {next : Array UInt32} {s pos : UInt32} {xs pre post : List Nat}
    (h : FList next s.toNat xs) (hpos : s.toNat :: xs = pre ++ pos.toNat :: post) (fuel : Nat) :
    ∃ r next', forward_erase_after next s pos fuel = some (r, next') ∧
      ((post = [] ∧ r = NIL ∧ next' = next) ∨
        (∃ rest xs', post = r.toNat :: rest ∧ s.toNat :: xs' = pre ++ pos.toNat :: rest ∧
          FList next' s.toNat xs' ∧ Fn next' r.toNat = r.toNat ∧ next'.size = next.size ∧
          ∀ j, j ≠ r.toNat → j ≠ pos.toNat → Fn next' j = Fn next j)) := by
  have sg := h.seg
  have nd := h.nodup
  rw [hpos] at sg nd
  have hposm : pos.toNat < next.size := sg.lt _ (by simp)
  have suf := sg.suffix
  unfold forward_erase_after
  dsimp only
  cases post with
  | nil =>
    have hv : next.getD pos.toNat (0 : UInt32) = s := UInt32.toNat_inj.mp suf
    have k : ((next.getD pos.toNat (0 : UInt32)) == s) = true := by rw [hv]; simp
    rw [if_pos k]
    exact ⟨NIL, next, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
  | cons v rest =>
    obtain ⟨hv, hvm, _⟩ := suf
    have hv' : (next.getD pos.toNat (0 : UInt32)).toNat = v := hv
    have hvs : v ≠ s.toNat := by
      intro c
      cases pre with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hpos
        simp only [List.nil_append] at nd
        exact (List.nodup_cons.mp nd).1 (by rw [← hpos.1, c]; simp)
      | cons a pre' =>
        simp only [List.cons_append, List.cons.injEq] at hpos
        simp only [List.cons_append] at nd
        exact (List.nodup_cons.mp nd).1 (by rw [← hpos.1, c]; simp)
    have k : ¬ ((next.getD pos.toNat (0 : UInt32)) == s) = true := by
      rw [beq_iff_eq]
      intro c
      exact hvs (by rw [← hv', c])
    rw [if_neg k]
    have e : Fn ((next.setIfInBounds pos.toNat (next.getD (next.getD pos.toNat (0 : UInt32)).toNat
        (0 : UInt32))).setIfInBounds (next.getD pos.toNat (0 : UInt32)).toNat
        (next.getD pos.toNat (0 : UInt32))) = upd (upd (Fn next) pos.toNat (Fn next v)) v v := by
      rw [Fn_set (by rw [Array.size_setIfInBounds, hv']; exact hvm), Fn_set hposm, hv']
      rfl
    obtain ⟨xs', hxs'⟩ := cons_shape hpos rest
    refine ⟨_, _, rfl, Or.inr ⟨rest, xs', by rw [hv'], hxs', ⟨by simpa using h.nsz, ?_, ?_⟩, ?_,
      by simp, ?_⟩⟩
    · rw [hxs', e, Array.size_setIfInBounds, Array.size_setIfInBounds]
      exact seg_erase pre s.toNat sg nd
    · rw [hxs']
      exact nodup_del nd
    · rw [e, hv']
      simp
    · intro j h1 h2
      rw [hv'] at h1
      rw [e]
      simp [h1, h2]

/-- `forward_pop_front`: `NIL` and no change on the empty list; otherwise
the first element is returned, removed and reset to unlinked. -/
theorem forward_pop_front_spec {next : Array UInt32} {s : UInt32} {xs : List Nat}
    (h : FList next s.toNat xs) (fuel : Nat) :
    ∃ r next', forward_pop_front next s fuel = some (r, next') ∧
      ((xs = [] ∧ r = NIL ∧ next' = next) ∨
        (∃ rest, xs = r.toNat :: rest ∧ FList next' s.toNat rest ∧ Fn next' r.toNat = r.toNat ∧
          next'.size = next.size ∧
          ∀ j, j ≠ r.toNat → j ≠ s.toNat → Fn next' j = Fn next j)) := by
  obtain ⟨r, next', e, hr⟩ := forward_erase_after_spec (pre := []) (post := xs) h rfl fuel
  unfold forward_pop_front
  simp only [e, bind, Option.bind]
  refine ⟨r, next', rfl, ?_⟩
  rcases hr with h1 | ⟨rest, xs', h1, h2, h3, h4, h5, h6⟩
  · exact Or.inl h1
  · simp only [List.nil_append, List.cons.injEq, true_and] at h2
    rw [h2] at h3
    exact Or.inr ⟨rest, h1, h3, h4, h5, h6⟩

/-! ## The FIFO queue -/

/-- The queue holds the sequence `xs`, oldest first. -/
structure QList (q : Array Queue) (next : Array UInt32) (xs : List Nat) : Prop where
  qpos : 0 < q.size
  nsz : next.size < 4294967296
  seg : Seg (Fn next) next.size NILn (Qh q) xs
  nodup : xs.Nodup
  tail : (xs = [] ∧ Qt q = NILn) ∨ ∃ pre, xs = pre ++ [Qt q]

theorem QList.nil_iff {q : Array Queue} {next : Array UInt32} {xs : List Nat}
    (h : QList q next xs) : xs = [] ↔ Qh q = NILn := by
  constructor
  · intro e
    have sg := h.seg
    rw [e] at sg
    exact sg
  · intro e
    cases xs with
    | nil => rfl
    | cons y ys =>
      have sg := h.seg
      obtain ⟨e1, hy, _⟩ := sg
      have := h.nsz
      unfold NILn at e
      omega

/-- `queue_init` on a header array with a slot gives the empty queue,
whatever the links hold. -/
theorem queue_init_spec {q : Array Queue} (next : Array UInt32) (hq : 0 < q.size)
    (hn : next.size < 4294967296) (fuel : Nat) :
    ∃ q', queue_init q fuel = some ((), q') ∧ QList q' next [] := by
  have e1 : Qh (q.setIfInBounds 0 ({ head := NIL, tail := NIL } : Queue)) = NILn := by
    unfold Qh
    rw [getD_set _ _ _ _ hq]
    rfl
  have e2 : Qt (q.setIfInBounds 0 ({ head := NIL, tail := NIL } : Queue)) = NILn := by
    unfold Qt
    rw [getD_set _ _ _ _ hq]
    rfl
  exact ⟨_, rfl, ⟨by simpa using hq, hn, e1, List.nodup_nil, Or.inl ⟨rfl, e2⟩⟩⟩

/-- `queue_front` returns the oldest element, `NIL` when empty. -/
theorem queue_front_spec {q : Array Queue} {next : Array UInt32} {xs : List Nat}
    (h : QList q next xs) (fuel : Nat) :
    ∃ r, queue_front q fuel = some (r, q) ∧ r.toNat = xs.head?.getD NILn := by
  refine ⟨_, rfl, ?_⟩
  have sg := h.seg
  cases xs with
  | nil => exact sg
  | cons y ys => exact sg.1

/-- `queue_push_back` of a hook that is in range and not in the queue:
the sequence gains it at the end. -/
theorem queue_push_back_spec {q : Array Queue} {next : Array UInt32} {xs : List Nat} {i : UInt32}
    (h : QList q next xs) (hi : i.toNat < next.size) (hnew : i.toNat ∉ xs) (fuel : Nat) :
    ∃ q' next', queue_push_back q next i fuel = some ((), q', next') ∧
      QList q' next' (xs ++ [i.toNat]) ∧ q'.size = q.size ∧ next'.size = next.size := by
  have hq := h.qpos
  unfold queue_push_back
  dsimp only
  rcases h.tail with ⟨he, ht⟩ | ⟨pre, he⟩
  · have ht' : (q.getD 0 (default : Queue)).tail = NIL := (nil_iff _).mpr ht
    have k : ((q.getD 0 (default : Queue)).tail == NIL) = true := by rw [ht']; rfl
    rw [if_pos k]
    simp only [bind, Option.bind, pure]
    have hq1 : 0 < (q.setIfInBounds 0 { (q.getD 0 (default : Queue)) with head := i }).size := by
      rw [Array.size_setIfInBounds]; exact hq
    refine ⟨_, _, rfl, ⟨by simpa using hq, by simpa using h.nsz, ?_, ?_, ?_⟩, by simp, by simp⟩
    · rw [Qh_set_tail hq1, Qh_set_head hq, Fn_set hi, Array.size_setIfInBounds, he]
      exact ⟨rfl, hi, by simp [Seg]; rfl⟩
    · rw [he]; simp
    · right
      refine ⟨[], ?_⟩
      rw [Qt_set_tail hq1, he]
  · have sg := h.seg
    have nd := h.nodup
    rw [he] at sg nd hnew
    have htm : Qt q < next.size := sg.lt _ (by simp)
    have hnil : Fn next (Qt q) = NILn := sg.suffix
    have ht' : (q.getD 0 (default : Queue)).tail ≠ NIL := by
      intro c
      have : Qt q = NILn := (nil_iff _).mp c
      have := h.nsz
      unfold NILn at *
      omega
    have k : ¬ ((q.getD 0 (default : Queue)).tail == NIL) = true := by
      rw [beq_iff_eq]; exact ht'
    rw [if_neg k]
    simp only [bind, Option.bind, pure]
    have e : Fn ((next.setIfInBounds i.toNat NIL).setIfInBounds
        (q.getD 0 (default : Queue)).tail.toNat i)
        = upd (upd (Fn next) i.toNat (Fn next (Qt q))) (Qt q) i.toNat := by
      rw [Fn_set (by rw [Array.size_setIfInBounds]; exact htm), Fn_set hi, hnil]
      rfl
    refine ⟨_, _, rfl, ⟨by simpa using hq, by simpa using h.nsz, ?_, ?_, ?_⟩, by simp, by simp⟩
    · rw [Qh_set_tail hq, e, Array.size_setIfInBounds, Array.size_setIfInBounds, he]
      have := seg_insert (post := []) hi pre (Qh q) sg nd hnew
      simpa using this
    · rw [he]
      have := nodup_ins nd hnew
      simpa using this
    · right
      refine ⟨pre ++ [Qt q], ?_⟩
      rw [Qt_set_tail hq, he]

/-- `queue_push_front` of a hook that is in range and not in the queue:
the sequence gains it at the front. -/
theorem queue_push_front_spec {q : Array Queue} {next : Array UInt32} {xs : List Nat} {i : UInt32}
    (h : QList q next xs) (hi : i.toNat < next.size) (hnew : i.toNat ∉ xs) (fuel : Nat) :
    ∃ q' next', queue_push_front q next i fuel = some ((), q', next') ∧
      QList q' next' (i.toNat :: xs) ∧ q'.size = q.size ∧ next'.size = next.size := by
  have hq := h.qpos
  have e : Fn (next.setIfInBounds i.toNat (q.getD 0 (default : Queue)).head)
      = upd (Fn next) i.toNat (Qh q) := Fn_set hi _
  have sg' : Seg (upd (Fn next) i.toNat (Qh q)) next.size NILn i.toNat (i.toNat :: xs) := by
    refine ⟨rfl, hi, ?_⟩
    have e1 : upd (Fn next) i.toNat (Qh q) i.toNat = Qh q := by simp
    rw [e1]
    refine Seg.congr ?_ h.seg
    intro y hy
    have : y ≠ i.toNat := fun c => hnew (by rw [← c]; exact hy)
    simp [this]
  unfold queue_push_front
  dsimp only
  by_cases hx : xs = []
  · have hh : (q.getD 0 (default : Queue)).head = NIL := (nil_iff _).mpr (h.nil_iff.mp hx)
    have k : ((q.getD 0 (default : Queue)).head == NIL) = true := by rw [hh]; rfl
    rw [if_pos k]
    simp only [bind, Option.bind, pure]
    have hq1 : 0 < (q.setIfInBounds 0 { (q.getD 0 (default : Queue)) with tail := i }).size := by
      rw [Array.size_setIfInBounds]; exact hq
    refine ⟨_, _, rfl, ⟨by simpa using hq, by simpa using h.nsz, ?_, ?_, ?_⟩, by simp, by simp⟩
    · rw [Qh_set_head hq1, e, Array.size_setIfInBounds]
      exact sg'
    · exact List.nodup_cons.mpr ⟨hnew, h.nodup⟩
    · right
      refine ⟨[], ?_⟩
      rw [Qt_set_head hq1, Qt_set_tail hq, hx]
      rfl
  · have hh : (q.getD 0 (default : Queue)).head ≠ NIL :=
      fun c => hx (h.nil_iff.mpr ((nil_iff _).mp c))
    have k : ¬ ((q.getD 0 (default : Queue)).head == NIL) = true := by
      rw [beq_iff_eq]; exact hh
    rw [if_neg k]
    simp only [bind, Option.bind, pure]
    refine ⟨_, _, rfl, ⟨by simpa using hq, by simpa using h.nsz, ?_, ?_, ?_⟩, by simp, by simp⟩
    · rw [Qh_set_head hq, e, Array.size_setIfInBounds]
      exact sg'
    · exact List.nodup_cons.mpr ⟨hnew, h.nodup⟩
    · rcases h.tail with ⟨he, _⟩ | ⟨pre, he⟩
      · exact absurd he hx
      · right
        refine ⟨i.toNat :: pre, ?_⟩
        rw [Qt_set_head hq, List.cons_append, ← he]

/-- `queue_pop_front`: `NIL` and no change on the empty queue; otherwise
the oldest element is returned, removed and reset to unlinked. -/
theorem queue_pop_front_spec {q : Array Queue} {next : Array UInt32} {xs : List Nat}
    (h : QList q next xs) (fuel : Nat) :
    ∃ r q' next', queue_pop_front q next fuel = some (r, q', next') ∧
      ((xs = [] ∧ r = NIL ∧ q' = q ∧ next' = next) ∨
        (∃ rest, xs = r.toNat :: rest ∧ QList q' next' rest ∧ Fn next' r.toNat = r.toNat ∧
          q'.size = q.size ∧ next'.size = next.size)) := by
  have hq := h.qpos
  unfold queue_pop_front
  dsimp only
  cases xs with
  | nil =>
    have hh : (q.getD 0 (default : Queue)).head = NIL := (nil_iff _).mpr (h.nil_iff.mp rfl)
    have k : ((q.getD 0 (default : Queue)).head == NIL) = true := by rw [hh]; rfl
    rw [if_pos k]
    exact ⟨NIL, q, next, rfl, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
  | cons x rest =>
    have hh : (q.getD 0 (default : Queue)).head ≠ NIL :=
      fun c => by have := h.nil_iff.mpr ((nil_iff _).mp c); cases this
    have k : ¬ ((q.getD 0 (default : Queue)).head == NIL) = true := by
      rw [beq_iff_eq]; exact hh
    rw [if_neg k]
    obtain ⟨hx, hxm, ht⟩ := h.seg
    have hx' : (q.getD 0 (default : Queue)).head.toNat = x := hx
    have ndc := List.nodup_cons.mp h.nodup
    have e : Fn (next.setIfInBounds (q.getD 0 (default : Queue)).head.toNat
        (q.getD 0 (default : Queue)).head) = upd (Fn next) x x := by
      rw [Fn_set (by rw [hx']; exact hxm), hx']
    have sg' : Seg (upd (Fn next) x x) next.size NILn (Fn next x) rest := by
      refine Seg.congr ?_ ht
      intro y hy
      have : y ≠ x := fun c => ndc.1 (by rw [← c]; exact hy)
      simp [this]
    have hq1 : 0 < (q.setIfInBounds 0 { (q.getD 0 (default : Queue)) with
        head := next.getD (q.getD 0 (default : Queue)).head.toNat (0 : UInt32) }).size := by
      rw [Array.size_setIfInBounds]; exact hq
    have hfol : (next.getD (q.getD 0 (default : Queue)).head.toNat (0 : UInt32)).toNat
        = Fn next x := by rw [hx']; rfl
    by_cases hr : rest = []
    · have hf : next.getD (q.getD 0 (default : Queue)).head.toNat (0 : UInt32) = NIL := by
        apply (nil_iff _).mpr
        rw [hfol]
        rw [hr] at ht
        exact ht
      have k2 : ((next.getD (q.getD 0 (default : Queue)).head.toNat (0 : UInt32)) == NIL)
          = true := by rw [hf]; rfl
      rw [if_pos k2]
      simp only [bind, Option.bind, pure]
      refine ⟨_, _, _, rfl, Or.inr ⟨rest, by rw [hx'], ⟨by simpa using hq, by simpa using h.nsz,
        ?_, ndc.2, ?_⟩, ?_, by simp, by simp⟩⟩
      · rw [Qh_set_tail hq1, Qh_set_head hq, e, Array.size_setIfInBounds, hfol]
        exact sg'
      · left
        refine ⟨hr, ?_⟩
        rw [Qt_set_tail hq1]
        rfl
      · rw [e, hx']
        simp
    · have hf : next.getD (q.getD 0 (default : Queue)).head.toNat (0 : UInt32) ≠ NIL := by
        intro c
        have c2 := (nil_iff _).mp c
        rw [hfol] at c2
        cases rest with
        | nil => exact hr rfl
        | cons y ys =>
          obtain ⟨e1, hy, _⟩ := ht
          have := h.nsz
          unfold NILn at c2
          omega
      have k2 : ¬ ((next.getD (q.getD 0 (default : Queue)).head.toNat (0 : UInt32)) == NIL)
          = true := by rw [beq_iff_eq]; exact hf
      rw [if_neg k2]
      simp only [bind, Option.bind, pure]
      refine ⟨_, _, _, rfl, Or.inr ⟨rest, by rw [hx'], ⟨by simpa using hq, by simpa using h.nsz,
        ?_, ndc.2, ?_⟩, ?_, by simp, by simp⟩⟩
      · rw [Qh_set_head hq, e, Array.size_setIfInBounds, hfol]
        exact sg'
      · rcases h.tail with ⟨he, _⟩ | ⟨pre, he⟩
        · cases he
        · right
          rw [Qt_set_head hq]
          cases pre with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at he
            exact absurd he.2 hr
          | cons a pre' =>
            simp only [List.cons_append, List.cons.injEq] at he
            exact ⟨pre', he.2⟩
      · rw [e, hx']
        simp

/-! ## The unchecked preconditions

Evaluated by the kernel on the extraction. -/

/-- `forward_insert_after` of a hook that is in the list already: from the
list 1, 2 with sentinel 0, inserting 1 after 2 leaves the list 1; hook 2 is
no longer reachable from the sentinel. -/
theorem insert_after_member_drops :
    forward_insert_after #[1, 2, 0] 2 1 40 = some ((), #[1, 0, 1]) := by decide

/-- `forward_erase_after` with a `pos` that is in another list: list 0 is
empty and list 1 holds hook 2; erasing after 2 in list 0 unlinks and
returns the sentinel of list 1. -/
theorem erase_after_foreign_pos :
    forward_erase_after #[0, 2, 1] 0 2 40 = some (1, #[0, 1, 2]) := by decide

/-- `queue_push_back` of a hook that is in the queue already: from the
queue 1, 2, pushing 1 leaves the queue 1; hook 2 is no longer reachable
from the head. -/
theorem push_back_member_drops :
    queue_push_back #[⟨1, 2⟩] #[0, 2, NIL] 1 40 = some ((), #[⟨1, 1⟩], #[0, NIL, 1]) := by
  decide

end Oak.Stdlib.Intrusive.Forward
