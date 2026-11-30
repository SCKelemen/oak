import Oak.Stdlib.IntrusiveForward

/-!
# Oak.Stdlib.IntrusiveForwardWalk — the walks of the singly linked list and the queue

Universal theorems about `forward_size`, `forward_previous`,
`forward_erase` and `queue_size` of `stdlib/intrusive_list.oak`, on the
extraction, over `FList` and `QList` of `Oak.Stdlib.IntrusiveForward`.

- `forward_size_spec`, `queue_size_spec`: the walk returns the length of
  the sequence and changes nothing. The step bound `len(next)` is never
  reached: the hooks of a list are distinct indices of the array
  (`FList.length_lt`).
- `forward_previous_spec`: for a hook `i` other than the sentinel, the
  result is the hook directly before `i` in `s :: xs` when `i` is an
  element, and `NIL` when it is not.
- `forward_erase_spec`: an element is removed from the sequence and reset
  to unlinked, and the result is `true`; `forward_erase_absent`: the
  sentinel itself, or a hook that is not an element, gives `false` and no
  change.

Not proved: `forward_reverse`, `forward_splice_after`, `forward_validate`,
`queue_append`, `queue_validate` and the safe-mode forms.
-/

namespace Oak.Stdlib.Intrusive.Forward

open Oak.Stdlib.Intrusive
open Oak.Stdlib.Intrusive.Heap (upd upd_apply length_le_of_nodup_subset add1)
open Oak.Stdlib.Intrusive.HashSet (NILn nil_iff getD_set)

/-- Pigeonhole: the sentinel and the elements are distinct hooks. -/
theorem FList.length_lt {next : Array UInt32} {s : Nat} {xs : List Nat} (h : FList next s xs) :
    xs.length + 1 ≤ next.size := by
  have := length_le_of_nodup_subset (A := s :: xs) (B := List.range next.size) h.nodup
    (fun a ha => List.mem_range.mpr (h.seg.lt a ha))
  simpa using this

theorem usize {next : Array UInt32} (hn : next.size < 4294967296) :
    next.size.toUInt32.toNat = next.size := by
  rw [Nat.toUInt32, UInt32.toNat_ofNat']
  exact Nat.mod_eq_of_lt hn

/-! ## `forward_size` and `queue_size` -/

theorem fsize_loop (next : Array UInt32) (s bound : UInt32) (hb : bound.toNat = next.size)
    (hn : next.size < 4294967296) :
    ∀ (ys : List Nat) (i count : UInt32) (fuel : Nat),
      Seg (Fn next) next.size s.toNat i.toNat ys → s.toNat ∉ ys →
      count.toNat + ys.length < next.size → ys.length < fuel →
      ∃ cnt i', forward_size.loop1 next s bound count i fuel = some (cnt, i') ∧
        cnt.toNat = count.toNat + ys.length := by
  intro ys
  induction ys with
  | nil =>
    intro i count fuel sg _ _ hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    have his : i = s := UInt32.toNat_inj.mp sg
    refine ⟨count, i, ?_, by simp⟩
    rw [forward_size.loop1]
    simp [his]
  | cons y ys ih =>
    intro i count fuel sg hs hc hf
    simp only [List.length_cons] at hc hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    obtain ⟨hiy, hy, sg'⟩ := sg
    have hne : i ≠ s := fun e => hs (by rw [← e, hiy]; simp)
    have hlt : count < bound := UInt32.lt_iff_toNat_lt.mpr (by rw [hb]; omega)
    have hcond : ((i != s) && decide (count < bound)) = true := by simp [hne, hlt]
    have hc1 : (count + 1).toNat = count.toNat + 1 := add1 _ (by omega)
    obtain ⟨cnt, i', e, hcnt⟩ := ih (next.getD i.toNat 0) (count + 1) f
      (by
        show Seg (Fn next) next.size s.toNat (Fn next i.toNat) ys
        rw [hiy]
        exact sg')
      (fun hm => hs (List.mem_cons_of_mem _ hm)) (by rw [hc1]; omega) (by omega)
    refine ⟨cnt, i', ?_, by rw [hcnt, hc1]; simp only [List.length_cons]; omega⟩
    rw [forward_size.loop1, if_pos hcond]
    exact e

/-- **`forward_size` returns the length of the sequence** and leaves the
links alone, with fuel above the length. -/
theorem forward_size_spec {next : Array UInt32} {s : UInt32} {xs : List Nat}
    (h : FList next s.toNat xs) (fuel : Nat) (hf : xs.length < fuel) :
    ∃ r, forward_size next s fuel = some (r, next) ∧ r.toNat = xs.length := by
  have hlen := h.length_lt
  have z0 : (0 : UInt32).toNat = 0 := rfl
  obtain ⟨cnt, i', e, hcnt⟩ := fsize_loop next s next.size.toUInt32 (usize h.nsz) h.nsz xs
    (next.getD s.toNat 0) 0 fuel h.seg.2.2 (List.nodup_cons.mp h.nodup).1
    (by rw [z0]; omega) hf
  refine ⟨cnt, ?_, by rw [hcnt, z0]; omega⟩
  unfold forward_size
  simp only [e, bind, Option.bind, pure]

theorem qsize_loop (next : Array UInt32) (bound : UInt32) (hb : bound.toNat = next.size)
    (hn : next.size < 4294967296) :
    ∀ (ys : List Nat) (i count : UInt32) (fuel : Nat),
      Seg (Fn next) next.size NILn i.toNat ys →
      count.toNat + ys.length ≤ next.size → ys.length < fuel →
      ∃ cnt i', queue_size.loop1 next bound count i fuel = some (cnt, i') ∧
        cnt.toNat = count.toNat + ys.length := by
  intro ys
  induction ys with
  | nil =>
    intro i count fuel sg _ hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    have his : i = NIL := (nil_iff i).mpr sg
    refine ⟨count, i, ?_, by simp⟩
    rw [queue_size.loop1]
    simp [his]
  | cons y ys ih =>
    intro i count fuel sg hc hf
    simp only [List.length_cons] at hc hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    obtain ⟨hiy, hy, sg'⟩ := sg
    have hne : i ≠ NIL := by
      intro e
      have := (nil_iff i).mp e
      unfold NILn at this
      omega
    have hlt : count < bound := UInt32.lt_iff_toNat_lt.mpr (by rw [hb]; omega)
    have hcond : ((i != NIL) && decide (count < bound)) = true := by simp [hne, hlt]
    have hc1 : (count + 1).toNat = count.toNat + 1 := add1 _ (by omega)
    obtain ⟨cnt, i', e, hcnt⟩ := ih (next.getD i.toNat 0) (count + 1) f
      (by
        show Seg (Fn next) next.size NILn (Fn next i.toNat) ys
        rw [hiy]
        exact sg')
      (by rw [hc1]; omega) (by omega)
    refine ⟨cnt, i', ?_, by rw [hcnt, hc1]; simp only [List.length_cons]; omega⟩
    rw [queue_size.loop1, if_pos hcond]
    exact e

/-- **`queue_size` returns the length of the sequence** and leaves the
queue alone, with fuel above the length. -/
theorem queue_size_spec {q : Array Queue} {next : Array UInt32} {xs : List Nat}
    (h : QList q next xs) (fuel : Nat) (hf : xs.length < fuel) :
    ∃ r, queue_size q next fuel = some (r, q, next) ∧ r.toNat = xs.length := by
  have hlen : xs.length ≤ next.size := by
    have := length_le_of_nodup_subset (A := xs) (B := List.range next.size) h.nodup
      (fun a ha => List.mem_range.mpr (h.seg.lt a ha))
    simpa using this
  have z0 : (0 : UInt32).toNat = 0 := rfl
  obtain ⟨cnt, i', e, hcnt⟩ := qsize_loop next next.size.toUInt32 (usize h.nsz) h.nsz xs
    (q.getD 0 (default : Queue)).head 0 fuel h.seg (by rw [z0]; omega) hf
  refine ⟨cnt, ?_, by rw [hcnt, z0]; omega⟩
  unfold queue_size
  simp only [e, bind, Option.bind, pure]

/-! ## `forward_previous` and `forward_erase` -/

/-- A later hook of a list without repetition is not its first. -/
theorem later_ne_head {s y p : Nat} {xs pre rest : List Nat} (nd : (s :: xs).Nodup)
    (hsp : s :: xs = pre ++ p :: y :: rest) : y ≠ s := by
  intro c
  rw [hsp] at nd
  cases pre with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at hsp
    simp only [List.nil_append] at nd
    exact (List.nodup_cons.mp nd).1 (by rw [← hsp.1, ← c]; simp)
  | cons a pre' =>
    simp only [List.cons_append, List.cons.injEq] at hsp
    simp only [List.cons_append] at nd
    exact (List.nodup_cons.mp nd).1 (by rw [← hsp.1, ← c]; simp)

/-- A list without repetition splits at an element in one way. -/
theorem split_unique {x : Nat} : ∀ {a b c d : List Nat}, (a ++ x :: b).Nodup →
    a ++ x :: b = c ++ x :: d → a = c ∧ b = d := by
  intro a
  induction a with
  | nil =>
    intro b c d nd e
    cases c with
    | nil =>
      simp only [List.nil_append, List.cons.injEq, true_and] at e
      exact ⟨rfl, e⟩
    | cons z c' =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at e
      simp only [List.nil_append] at nd
      exact absurd (by rw [e.2]; simp) (List.nodup_cons.mp nd).1
  | cons y a' ih =>
    intro b c d nd e
    simp only [List.cons_append] at nd
    cases c with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at e
      exact absurd (by rw [e.1]; simp) (List.nodup_cons.mp nd).1
    | cons z c' =>
      simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨h1, h2⟩ := ih (List.nodup_cons.mp nd).2 e.2
      exact ⟨by rw [e.1, h1], h2⟩

theorem fprev_loop {next : Array UInt32} {s i bound : UInt32} {xs : List Nat}
    (h : FList next s.toNat xs) (hb : bound.toNat = next.size) :
    ∀ (rest pre : List Nat) (p steps : UInt32) (fuel : Nat),
      s.toNat :: xs = pre ++ p.toNat :: rest → i.toNat ∉ pre ++ [p.toNat] →
      steps.toNat + rest.length < next.size → rest.length < fuel →
      ∃ r st, forward_previous.loop1 next s i bound p steps fuel = some (r, st) ∧
        ((∃ pre' post, s.toNat :: xs = pre' ++ r.toNat :: i.toNat :: post ∧
            next.getD r.toNat 0 = i) ∨
          (i.toNat ∉ xs ∧ next.getD r.toNat 0 = s)) := by
  have hn := h.nsz
  intro rest
  induction rest with
  | nil =>
    intro pre p steps fuel hsp hni _ hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    have sg := h.seg
    rw [hsp] at sg
    have hv : next.getD p.toNat (0 : UInt32) = s := UInt32.toNat_inj.mp sg.suffix
    refine ⟨p, steps, ?_, Or.inr ⟨fun hm => hni ?_, hv⟩⟩
    · rw [forward_previous.loop1, hv]
      simp
    · have : i.toNat ∈ s.toNat :: xs := List.mem_cons_of_mem _ hm
      rw [hsp] at this
      exact this
  | cons y rest ih =>
    intro pre p steps fuel hsp hni hst hf
    simp only [List.length_cons] at hst hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have sg := h.seg
    rw [hsp] at sg
    obtain ⟨hv, _, _⟩ := sg.suffix
    have hv' : (next.getD p.toNat (0 : UInt32)).toNat = y := hv
    by_cases c : y = i.toNat
    · have hvi : next.getD p.toNat (0 : UInt32) = i := UInt32.toNat_inj.mp (hv'.trans c)
      refine ⟨p, steps, ?_, Or.inl ⟨pre, rest, by rw [hsp, c], hvi⟩⟩
      rw [forward_previous.loop1, hvi]
      simp
    · have hys : y ≠ s.toNat := later_ne_head h.nodup hsp
      have h1 : next.getD p.toNat (0 : UInt32) ≠ i := fun e => c (by rw [← hv', e])
      have h2 : next.getD p.toNat (0 : UInt32) ≠ s := fun e => hys (by rw [← hv', e])
      have hlt : steps < bound := UInt32.lt_iff_toNat_lt.mpr (by rw [hb]; omega)
      have hk : ((((next.getD p.toNat (0 : UInt32)) != i) &&
          ((next.getD p.toNat (0 : UInt32)) != s)) && decide (steps < bound)) = true := by
        rw [Bool.and_eq_true, Bool.and_eq_true]
        exact ⟨⟨bne_iff_ne.mpr h1, bne_iff_ne.mpr h2⟩, decide_eq_true hlt⟩
      have hs1 : (steps + 1).toNat = steps.toNat + 1 := add1 _ (by omega)
      obtain ⟨r, st, e, hr⟩ := ih (pre ++ [p.toNat]) (next.getD p.toNat 0) (steps + 1) f
        (by rw [hsp, hv']; simp)
        (by
          rw [hv']
          intro hm
          rcases List.mem_append.mp hm with a | a
          · exact hni a
          · have e2 : i.toNat = y := by simpa using a
            exact c e2.symm)
        (by rw [hs1]; omega) (by omega)
      refine ⟨r, st, ?_, hr⟩
      rw [forward_previous.loop1, if_pos hk]
      exact e

/-- **`forward_previous` finds the hook before `i`.** For `i` other than
the sentinel: the hook directly before `i` in `s :: xs` when `i` is an
element, `NIL` when it is not; the links are unchanged. -/
theorem forward_previous_spec {next : Array UInt32} {s i : UInt32} {xs : List Nat}
    (h : FList next s.toNat xs) (his : i ≠ s) (fuel : Nat) (hf : xs.length < fuel) :
    ∃ r, forward_previous next s i fuel = some (r, next) ∧
      ((∃ pre post, s.toNat :: xs = pre ++ r.toNat :: i.toNat :: post ∧
          next.getD r.toNat 0 = i) ∨
        (i.toNat ∉ xs ∧ r = NIL)) := by
  have hlen := h.length_lt
  have z0 : (0 : UInt32).toNat = 0 := rfl
  have hne : i.toNat ≠ s.toNat := fun e => his (UInt32.toNat_inj.mp e)
  obtain ⟨r, st, e, hr⟩ := fprev_loop (i := i) h (usize h.nsz) xs [] s 0 fuel rfl
    (by simpa using hne) (by rw [z0]; omega) hf
  rcases hr with ⟨pre, post, hsp, hv⟩ | ⟨hni, hv⟩
  · refine ⟨r, ?_, Or.inl ⟨pre, post, hsp, hv⟩⟩
    unfold forward_previous
    simp only [e, bind, Option.bind, pure]
    rw [hv]
    simp
  · refine ⟨NIL, ?_, Or.inr ⟨hni, rfl⟩⟩
    unfold forward_previous
    simp only [e, bind, Option.bind, pure]
    rw [hv]
    have : (s == i) = false := by
      rw [beq_eq_false_iff_ne]
      exact fun c => his c.symm
    simp [this]

/-- **`forward_erase` removes an element**: the result is `true`, the
sequence loses exactly that hook, and the hook is reset to unlinked. -/
theorem forward_erase_spec {next : Array UInt32} {s i : UInt32} {l1 l2 : List Nat}
    (h : FList next s.toNat (l1 ++ i.toNat :: l2)) (fuel : Nat)
    (hf : (l1 ++ i.toNat :: l2).length < fuel) :
    ∃ next', forward_erase next s i fuel = some (true, next') ∧
      FList next' s.toNat (l1 ++ l2) ∧ Fn next' i.toNat = i.toNat ∧
      next'.size = next.size := by
  have nd := h.nodup
  have his : i ≠ s := by
    intro e
    exact (List.nodup_cons.mp nd).1 (by rw [← e]; simp)
  have hbeq : ¬ ((i == s) = true) := by simpa using his
  obtain ⟨r, ep, hr⟩ := forward_previous_spec h his fuel hf
  rcases hr with ⟨pre, post, hsp, hv⟩ | ⟨hni, _⟩
  case inr => exact absurd (by simp) hni
  have hrlt : r.toNat < next.size := h.seg.lt _ (by rw [hsp]; simp)
  have hrn : ¬ ((r == NIL) = true) := by
    rw [beq_iff_eq]
    intro c
    have := (nil_iff r).mp c
    have := h.nsz
    unfold NILn at *
    omega
  obtain ⟨r', next', ea, hea⟩ := forward_erase_after_spec h (pos := r) hsp fuel
  have hcomp : forward_erase_after next s r fuel =
      some (i, (next.setIfInBounds r.toNat (next.getD i.toNat (0 : UInt32))).setIfInBounds
        i.toNat i) := by
    unfold forward_erase_after
    dsimp only
    rw [hv, if_neg hbeq]
    rfl
  rw [hcomp] at ea
  have er : i = r' := congrArg Prod.fst (Option.some.inj ea)
  have en : (next.setIfInBounds r.toNat (next.getD i.toNat (0 : UInt32))).setIfInBounds
      i.toNat i = next' := congrArg Prod.snd (Option.some.inj ea)
  rcases hea with ⟨c, _⟩ | ⟨rest, xs', hpost, hxs', hfl, hself, hsz, _⟩
  · cases c
  refine ⟨next', ?_, ?_, by rw [er]; exact hself, hsz⟩
  · unfold forward_erase
    rw [if_neg hbeq]
    simp only [ep, bind, Option.bind, pure]
    rw [if_neg hrn, en]
  · have e1 : (s.toNat :: l1) ++ i.toNat :: l2 = (pre ++ [r.toNat]) ++ i.toNat :: post := by
      simpa using hsp
    obtain ⟨ha, hb⟩ := split_unique (by simpa using nd) e1
    have hrest : rest = post := by
      simp only [List.cons.injEq] at hpost
      exact hpost.2.symm
    have : xs' = l1 ++ l2 := by
      have e2 : s.toNat :: xs' = s.toNat :: (l1 ++ l2) := by
        rw [hxs', hrest, hb]
        have : pre ++ r.toNat :: post = (pre ++ [r.toNat]) ++ post := by simp
        rw [this, ← ha]
        simp
      exact List.tail_eq_of_cons_eq e2
    rw [← this]
    exact hfl

/-- **`forward_erase` of the sentinel, or of a hook that is not an
element**, returns `false` and changes nothing. -/
theorem forward_erase_absent {next : Array UInt32} {s i : UInt32} {xs : List Nat}
    (h : FList next s.toNat xs) (hni : i.toNat ∉ xs) (fuel : Nat) (hf : xs.length < fuel) :
    forward_erase next s i fuel = some (false, next) := by
  by_cases his : i = s
  · unfold forward_erase
    simp [his]
  · have hbeq : ¬ ((i == s) = true) := by simpa using his
    obtain ⟨r, ep, hr⟩ := forward_previous_spec h his fuel hf
    rcases hr with ⟨pre, post, hsp, _⟩ | ⟨_, hrn⟩
    · exfalso
      have hm : i.toNat ∈ s.toNat :: xs := by rw [hsp]; simp
      rcases List.mem_cons.mp hm with e | e
      · exact his (UInt32.toNat_inj.mp e)
      · exact hni e
    · unfold forward_erase
      rw [if_neg hbeq]
      simp only [ep, bind, Option.bind, pure]
      rw [hrn]
      simp

end Oak.Stdlib.Intrusive.Forward
