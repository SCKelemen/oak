import Oak.Stdlib.IntrusiveListSort

/-!
# Oak.Stdlib.IntrusiveListSortLoops — `list_sort` on the extraction

`list_sort links keys s` (stdlib/intrusive_list.oak) is the bottom-up
merge sort of Linux `lib/list_sort.c` over the hooks. The model is `msort`
of `IntrusiveListSort.lean`.

## What is proved

- `list_sort_spec`: for every hook array whose size fits `u32`, every keys
  array and every list that satisfies the invariant of one list
  (`ValidAt`) for `xs`, with fuel at least twice the length plus two: the
  call returns an array in which the list satisfies `ValidAt` for
  `msort key xs` and every hook outside the list is untouched. With
  `msort_sorted`, `msort_perm` and `msort_stable` the result is sorted by
  key, a permutation of the input, and stable (`list_sort_sorted_stable`
  states the three together). `key j` is `keys.getD j 0`: a key read out
  of range is the default 0 of the extraction, where the compiled code
  traps, so the documented bound on member indices stays a precondition of
  the compiled function. No bound on the length is needed beyond the size
  of the hook array: the pending runs are stacked through the `prev`
  links, and the count of elements cannot wrap.
- `list_sort_repairs`: with two or more elements the only `prev` link the
  function reads is the sentinel's. The hypothesis is the `next` walk and
  `prev[s]` equal to the last element; every `prev` link of the list is
  rebuilt.
- `list_sort_refines`: on a ring structure the result is a ring structure,
  the list denotes `msort key xs` and every list with another sentinel
  denotes what it did.
- The loops: `phase_spec` (one iteration before the push: the walk over
  the trailing one bits of the count and the merge leave the stack
  `reduce count rs` behind the link it started from), `sort_loop1` (the
  first loop leaves the stack `feed`), `sort_loop3` (the pending runs are
  merged, each older run first), `sort_loop4` (the `prev` links are
  rebuilt). The pending runs are stacked through the `prev` links of
  their heads (`Stk`); the number of pending runs is the number of binary
  digits of the count (`Depth`, `reduce_length`), which is what keeps the
  walk inside the stack.
- `sort_stale_prev_drops` (evaluated by the kernel): the hypothesis on the
  sentinel's `prev` is needed and not checked. With `next` links that are
  a ring through 1 and 2 and `prev[s] = 1`, the call returns and the list
  is left with the element 1 only. `sort_single_keeps_prev`: a list of one
  element is returned as it is, a wrong `prev` link included.
-/

namespace Oak.Stdlib.Intrusive.ListSort

open Oak.Stdlib.IntrusiveRing
open Oak.Stdlib.Intrusive
open Oak.Stdlib.Intrusive.ListLoops
open Oak.Stdlib.Intrusive.ListMerge

/-! ## The pending stack -/

/-- `Stk N P p rs`: the pending runs `rs`, newest first, each a non-empty
run through `N`, are stacked through `P`: `p` is the head of the newest
run, `P` of the head of a run is the head of the run below it, and `NIL`
below the oldest. -/
def Stk (N P : Nat → Nat) : Nat → List (List Nat) → Prop
  | p, [] => p = nilN
  | p, r :: rs => r ≠ [] ∧ Run N p r ∧ Stk N P (P p) rs

/-- A stack survives any update that leaves the links of its hooks alone. -/
theorem stk_congr {N P N' P' : Nat → Nat} : ∀ (rs : List (List Nat)) (p : Nat),
    (∀ x, x ∈ flat rs → N' x = N x ∧ P' x = P x) → Stk N P p rs → Stk N' P' p rs := by
  intro rs
  induction rs with
  | nil => intro p _ h; exact h
  | cons r rs ih =>
    intro p h hs
    obtain ⟨hne, hr, hs'⟩ := hs
    have hp : p ∈ r := run_mem hr hne
    refine ⟨hne, run_congr r p (fun x hx => (h x (List.mem_append_right _ hx)).1) hr, ?_⟩
    rw [(h p (List.mem_append_right _ hp)).2]
    exact ih _ (fun x hx => h x (List.mem_append_left _ hx)) hs'

theorem reduce_perm (key : Nat → UInt64) : ∀ (rs : List (List Nat)) (bits : Nat),
    (flat (reduce key bits rs)).Perm (flat rs) := by
  intro rs
  induction rs with
  | nil =>
    intro bits
    rw [reduce_nil]
  | cons r rs ih =>
    intro bits
    by_cases hb : bits % 2 = 1
    · rw [reduce_odd key hb]
      exact (ih (bits / 2)).append (List.Perm.refl r)
    · by_cases h0 : bits = 0
      · rw [h0, reduce_zero]
      · cases rs with
        | nil =>
          have e : reduce key bits [r] = [r] := by simp [reduce, hb, h0]
          rw [e]
        | cons older rest =>
          rw [reduce_merge key hb h0]
          show (flat rest ++ merge key older r).Perm ((flat rest ++ older) ++ r)
          rw [List.append_assoc]
          exact (List.Perm.refl _).append (merge_perm key older r)

theorem feed_perm (key : Nat → UInt64) : ∀ (xs : List Nat) (c : Nat) (rs : List (List Nat)),
    (flat (feed key xs c rs)).Perm (flat rs ++ xs) := by
  intro xs
  induction xs with
  | nil =>
    intro c rs
    rw [List.append_nil]
    exact List.Perm.refl _
  | cons x xs ih =>
    intro c rs
    refine (ih (c + 1) ([x] :: reduce key c rs)).trans ?_
    show ((flat (reduce key c rs) ++ [x]) ++ xs).Perm (flat rs ++ x :: xs)
    rw [List.append_assoc]
    exact (reduce_perm key rs c).append (List.Perm.refl _)

/-- `Depth c k`: a count `c` of elements taken has `k` binary digits, the
number of pending runs. -/
def Depth (c k : Nat) : Prop := c < 2 ^ k ∧ (k = 0 ∨ 2 ^ (k - 1) ≤ c)

theorem depth_le {c k : Nat} (h : Depth c k) : k ≤ c := by
  rcases h.2 with e | e
  · omega
  · have := Nat.lt_two_pow_self (n := k - 1)
    omega

/-- Reducing merges two runs unless the count plus one is a power of two. -/
theorem reduce_length (key : Nat → UInt64) : ∀ (rs : List (List Nat)) (bits : Nat),
    Depth bits rs.length →
    (reduce key bits rs).length + (if bits + 1 = 2 ^ rs.length then 0 else 1) = rs.length := by
  intro rs
  induction rs with
  | nil =>
    intro bits h
    have h1 : bits < 2 ^ 0 := h.1
    have h0 : bits = 0 := by omega
    subst h0
    simp [reduce_nil]
  | cons r rs ih =>
    intro bits h
    obtain ⟨h1, h2⟩ := h
    simp only [List.length_cons] at h1 h2 ⊢
    have hp : 2 ^ (rs.length + 1) = 2 * 2 ^ rs.length := by rw [Nat.pow_succ, Nat.mul_comm]
    have h2' : 2 ^ rs.length ≤ bits := by
      rcases h2 with e | e
      · omega
      · simpa using e
    have hpos : 0 < 2 ^ rs.length := Nat.two_pow_pos _
    rw [hp] at h1
    by_cases hb : bits % 2 = 1
    · rw [reduce_odd key hb, List.length_cons]
      have hd : Depth (bits / 2) rs.length := by
        refine ⟨by omega, ?_⟩
        cases hl : rs.length with
        | zero => exact Or.inl rfl
        | succ m =>
          right
          rw [hl, Nat.pow_succ] at h2'
          simp only [Nat.add_sub_cancel]
          omega
      have := ih (bits / 2) hd
      split at this <;> split <;> omega
    · cases rs with
      | nil =>
        simp only [List.length_nil, Nat.pow_zero] at h1 h2'
        omega
      | cons older rest =>
        simp only [List.length_cons] at hp h1 h2' ⊢
        rw [reduce_merge key hb (by omega), if_neg (by omega)]
        simp only [List.length_cons]

/-- Pushing a run of one element after reducing keeps the number of
pending runs equal to the number of binary digits of the count. -/
theorem depth_push (key : Nat → UInt64) {rs : List (List Nat)}
    (h : Depth (flat rs).length rs.length) (x : Nat) :
    Depth (flat ([x] :: reduce key (flat rs).length rs)).length
      ([x] :: reduce key (flat rs).length rs).length := by
  have hl := reduce_length key rs _ h
  have hpl : (flat ([x] :: reduce key (flat rs).length rs)).length = (flat rs).length + 1 := by
    show (flat (reduce key (flat rs).length rs) ++ [x]).length = _
    rw [List.length_append, (reduce_perm key rs _).length_eq]
    rfl
  rw [hpl, List.length_cons]
  obtain ⟨h1, h2⟩ := h
  generalize (flat rs).length = c at *
  generalize (reduce key c rs).length = L at *
  generalize rs.length = k at *
  have hp : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [Nat.pow_succ, Nat.mul_comm]
  have hpos : 0 < 2 ^ L := Nat.two_pow_pos _
  refine ⟨?_, Or.inr ?_⟩
  · split at hl
    · have : L = k := by omega
      subst this
      omega
    · have : k = L + 1 := by omega
      subst this
      omega
  · simp only [Nat.add_sub_cancel]
    split at hl
    · have : L = k := by omega
      subst this
      omega
    · have : k = L + 1 := by omega
      subst this
      rcases h2 with e | e
      · omega
      · simp only [Nat.add_sub_cancel] at e
        omega

theorem odd_iff (b : UInt32) :
    ((b &&& (1 : UInt32)) != (0 : UInt32)) = true ↔ b.toNat % 2 = 1 := by
  have h1 : (b &&& (1 : UInt32)).toNat = b.toNat % 2 := by
    rw [UInt32.toNat_and]
    exact Nat.and_one_is_mod _
  constructor
  · intro h
    have hne : (b &&& (1 : UInt32)) ≠ 0 := by simpa using h
    have : (b &&& (1 : UInt32)).toNat ≠ 0 := fun e => hne (UInt32.toNat_inj.mp e)
    omega
  · intro h
    have hne : (b &&& (1 : UInt32)) ≠ 0 := by
      intro e
      rw [e] at h1
      have z0 : (0 : UInt32).toNat = 0 := rfl
      omega
    simpa using hne

theorem shift_toNat (b : UInt32) : (b >>> (1 : UInt32)).toNat = b.toNat / 2 := by
  rw [UInt32.toNat_shiftRight]
  rfl

/-- One iteration of the inner loop of `list_sort`. -/
theorem loop2_eq (cur : Array Link) (slot at_ bits : UInt32) (fuel : Nat) :
    list_sort.loop2 cur slot at_ bits (fuel + 1) =
      if bits.toNat % 2 = 1 then
        list_sort.loop2 cur at_ (cur.getD at_.toNat default).prev (bits >>> (1 : UInt32)) fuel
      else some (slot, at_, bits) := by
  rw [list_sort.loop2]
  by_cases h : bits.toNat % 2 = 1
  · rw [if_pos ((odd_iff bits).mpr h), if_pos h]
  · rw [if_neg (fun hc => h ((odd_iff bits).mp hc)), if_neg h]
    rfl

/-- The merge of one iteration of `list_sort`, after its inner loop
stopped at `at_` with the link to it held by `slot`. -/
def sortBranch (cur : Array Link) (keys : Array UInt64) (pending slot at_ bits : UInt32)
    (fuel : Nat) : Option (Array Link × UInt32) :=
  if bits ≠ 0 then
    (list_merge_runs cur keys (cur.getD at_.toNat default).prev at_ fuel).bind fun r =>
      if slot = NIL then
        some (setPrev r.2 r.1
          (cur.getD (cur.getD at_.toNat default).prev.toNat default).prev, r.1)
      else
        some (setPrev (setPrev r.2 r.1
          (cur.getD (cur.getD at_.toNat default).prev.toNat default).prev) slot r.1, pending)
  else some (cur, pending)

/-- The inner loop of `list_sort` followed by the merge. -/
def sortPhase (cur : Array Link) (keys : Array UInt64) (pending slot at_ bits : UInt32)
    (f2 fm : Nat) : Option (Array Link × UInt32) :=
  (list_sort.loop2 cur slot at_ bits f2).bind fun r =>
    sortBranch cur keys pending r.1 r.2.1 r.2.2 fm

theorem phase_even (cur : Array Link) (keys : Array UInt64) (pending slot at_ : UInt32)
    {bits : UInt32} (h : bits.toNat % 2 ≠ 1) (f fm : Nat) :
    sortPhase cur keys pending slot at_ bits (f + 1) fm =
      sortBranch cur keys pending slot at_ bits fm := by
  unfold sortPhase
  rw [loop2_eq, if_neg h]
  rfl

theorem phase_odd (cur : Array Link) (keys : Array UInt64) (pending slot at_ : UInt32)
    {bits : UInt32} (h : bits.toNat % 2 = 1) (f fm : Nat) :
    sortPhase cur keys pending slot at_ bits (f + 1) fm =
      sortPhase cur keys pending at_ (cur.getD at_.toNat default).prev (bits >>> (1 : UInt32))
        f fm := by
  unfold sortPhase
  rw [loop2_eq, if_pos h]

theorem branch_zero (cur : Array Link) (keys : Array UInt64) (pending slot at_ : UInt32)
    {bits : UInt32} (h : bits.toNat = 0) (fm : Nat) :
    sortBranch cur keys pending slot at_ bits fm = some (cur, pending) := by
  have h0 : bits = 0 := UInt32.toNat_inj.mp h
  unfold sortBranch
  rw [if_neg (fun hc => hc h0)]

theorem nextOf_of_getD {a b : Array Link} {j : Nat}
    (h : a.getD j default = b.getD j default) : nextOf a j = nextOf b j := by
  unfold nextOf
  rw [h]

theorem prevOf_of_getD {a b : Array Link} {j : Nat}
    (h : a.getD j default = b.getD j default) : prevOf a j = prevOf b j := by
  unfold prevOf
  rw [h]

theorem stack_facts {r older : List Nat} {rest : List (List Nat)}
    (h : (flat (r :: older :: rest)).Nodup) :
    (older ++ r).Nodup ∧ (∀ x, x ∈ flat rest → x ∉ older ++ r) ∧
      (∀ x, x ∈ older ++ r → x ∈ flat (r :: older :: rest)) ∧
      (∀ x, x ∈ flat rest → x ∈ flat (r :: older :: rest)) ∧
      older.length + r.length ≤ (flat (r :: older :: rest)).length := by
  simp only [flat] at h ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · hooks_tac
  · hooks_tac
  · hooks_tac
  · hooks_tac
  · simp only [List.length_append]
    omega

/-- What the link to the run reached says before and after a phase that
leaves it alone. -/
theorem slot_facts {cur : Array Link} {pending slot at_ : UInt32} {F : List Nat}
    (hsz : cur.size < 4294967296)
    (h : (slot = NIL ∧ at_ = pending) ∨
      (slot.toNat < cur.size ∧ slot.toNat ∉ F ∧ prevOf cur slot.toNat = at_.toNat)) :
    (slot = NIL → pending.toNat = at_.toNat) ∧
      (slot ≠ NIL → slot.toNat < cur.size ∧ slot.toNat ∉ F ∧
        prevOf cur slot.toNat = at_.toNat) := by
  rcases h with ⟨h1, h2⟩ | h
  · exact ⟨fun _ => by rw [h2], fun hc => absurd h1 hc⟩
  · exact ⟨fun hc => absurd hc (ne_NIL h.1 hsz), fun _ => h⟩

/-- **One iteration of `list_sort` before the push: the pending-stack
invariant.** From a link `slot` to the run at `at_` (the variable
`pending` itself when `slot` is `NIL`, else the `prev` of the hook
`slot`), with the runs `rs` stacked from `at_` and the bits of the count
not yet examined below `2 ^ rs.length`: the inner loop and the merge leave
the stack `reduce bits rs` behind that link, and change no `next` outside
the runs and no hook outside the runs and `slot`. -/
theorem phase_spec (keys : Array UInt64) (pending : UInt32) (fm : Nat) :
    ∀ (rs : List (List Nat)) (cur : Array Link) (slot at_ bits : UInt32) (f2 : Nat),
    cur.size < 4294967296 → (flat rs).Nodup → (∀ x, x ∈ flat rs → x < cur.size) →
    Stk (nextOf cur) (prevOf cur) at_.toNat rs → bits.toNat < 2 ^ rs.length →
    rs.length < f2 → (flat rs).length < fm →
    ((slot = NIL ∧ at_ = pending) ∨
      (slot.toNat < cur.size ∧ slot.toNat ∉ flat rs ∧ prevOf cur slot.toNat = at_.toNat)) →
    ∃ out pend' p', sortPhase cur keys pending slot at_ bits f2 fm = some (out, pend') ∧
      out.size = cur.size ∧
      Stk (nextOf out) (prevOf out) p' (reduce (keyOf keys) bits.toNat rs) ∧
      (slot = NIL → pend'.toNat = p') ∧
      (slot ≠ NIL → pend' = pending ∧ prevOf out slot.toNat = p') ∧
      (∀ j, j ∉ flat rs → nextOf out j = nextOf cur j) ∧
      (∀ j, j ∉ flat rs → (slot = NIL ∨ j ≠ slot.toNat) →
        out.getD j default = cur.getD j default) := by
  intro rs
  induction rs with
  | nil =>
    intro cur slot at_ bits f2 hsz hnd hlt hstk hbits hf2 hfm hslot
    obtain ⟨f, rfl⟩ : ∃ f, f2 = f + 1 := ⟨f2 - 1, by omega⟩
    have hb0 : bits.toNat = 0 := by
      simp only [List.length_nil, Nat.pow_zero] at hbits
      omega
    obtain ⟨s1, s2⟩ := slot_facts hsz hslot
    refine ⟨cur, pending, at_.toNat, ?_, rfl, ?_, s1, fun hs => ⟨rfl, (s2 hs).2.2⟩,
      fun _ _ => rfl, fun _ _ _ => rfl⟩
    · rw [phase_even _ _ _ _ _ (by omega), branch_zero _ _ _ _ _ hb0]
    · rw [reduce_nil]
      exact hstk
  | cons r rs ih =>
    intro cur slot at_ bits f2 hsz hnd hlt hstk hbits hf2 hfm hslot
    simp only [List.length_cons] at hf2 hbits
    obtain ⟨f, rfl⟩ : ∃ f, f2 = f + 1 := ⟨f2 - 1, by omega⟩
    obtain ⟨s1, s2⟩ := slot_facts hsz hslot
    obtain ⟨hne, hrr, hs'⟩ := hstk
    have hat : at_.toNat ∈ r := run_mem hrr hne
    have hatf : at_.toNat ∈ flat (r :: rs) := List.mem_append_right _ hat
    have hatl : at_.toNat < cur.size := hlt _ hatf
    have hatN : at_ ≠ NIL := ne_NIL hatl hsz
    by_cases hodd : bits.toNat % 2 = 1
    · -- Skip the run `r`: the link to the next run is the `prev` of its head.
      have hnd' : (flat rs ++ r).Nodup := hnd
      have hnd2 := List.nodup_append.mp hnd'
      have hatn : at_.toNat ∉ flat rs := fun hm => hnd2.2.2 _ hm _ hat rfl
      obtain ⟨out, pend', p', e, hsize, hstk', h1, h2, hN, hG⟩ :=
        ih cur at_ (cur.getD at_.toNat default).prev (bits >>> (1 : UInt32)) f hsz hnd2.1
          (fun x hx => hlt x (List.mem_append_left _ hx)) hs'
          (by rw [shift_toNat]; rw [Nat.pow_succ] at hbits; omega) (by omega)
          (by
            have : (flat (r :: rs)).length = (flat rs).length + r.length := List.length_append
            omega)
          (Or.inr ⟨hatl, hatn, rfl⟩)
      obtain ⟨hpe, hpp⟩ := h2 hatN
      refine ⟨out, pend', at_.toNat, by rw [phase_odd _ _ _ _ _ hodd]; exact e, hsize, ?_, ?_, ?_,
        fun j hj => hN j (fun hm => hj (List.mem_append_left _ hm)),
        fun j hj _ => hG j (fun hm => hj (List.mem_append_left _ hm))
          (Or.inr (fun e => hj (by rw [e]; exact hatf)))⟩
      · rw [reduce_odd _ hodd]
        refine ⟨hne, run_congr r _ (fun x hx => hN x (fun hm => hnd2.2.2 _ hm _ hx rfl)) hrr, ?_⟩
        rw [hpp, shift_toNat] at *
        exact hstk'
      · intro hs
        rw [hpe]
        exact s1 hs
      · intro hs
        obtain ⟨hl, hnin, hps⟩ := s2 hs
        refine ⟨hpe, ?_⟩
        rw [← hps]
        exact prevOf_of_getD (hG _ (fun hm => hnin (List.mem_append_left _ hm))
          (Or.inr (fun e => hnin (by rw [e]; exact hatf))))
    · by_cases hb0 : bits.toNat = 0
      · refine ⟨cur, pending, at_.toNat, ?_, rfl, ?_, s1, fun hs => ⟨rfl, (s2 hs).2.2⟩,
          fun _ _ => rfl, fun _ _ _ => rfl⟩
        · rw [phase_even _ _ _ _ _ hodd, branch_zero _ _ _ _ _ hb0]
        · rw [hb0, reduce_zero]
          exact ⟨hne, hrr, hs'⟩
      · -- Merge the run reached with the run below it.
        cases rs with
        | nil =>
          simp only [List.length_nil, Nat.pow_zero, Nat.pow_succ] at hbits
          omega
        | cons older rest =>
          obtain ⟨ho, hro, hsr⟩ := hs'
          obtain ⟨k1, k2, k3, k4, k5⟩ := stack_facts hnd
          obtain ⟨out1, head, e, hsz1, hrun, hP1, hfr1⟩ :=
            merge_runs_spec keys (first := (cur.getD at_.toNat default).prev) (second := at_) hsz
              ho hne hro hrr k1 (fun x hx => hlt x (k3 x hx)) fm (by omega)
          have hmne : merge (keyOf keys) older r ≠ [] := merge_ne_nil _ _ ho
          have hh : head.toNat ∈ older ++ r := by
            have := run_mem hrun hmne
            rcases (mem_merge _ _ _ _).mp this with h | h
            · exact List.mem_append_left _ h
            · exact List.mem_append_right _ h
          have hhf : head.toNat ∈ flat (r :: older :: rest) := k3 _ hh
          have hhl : head.toNat < out1.size := by rw [hsz1]; exact hlt _ hhf
          have hbne : bits ≠ 0 := fun e => hb0 (by rw [e]; rfl)
          have hbr : sortBranch cur keys pending slot at_ bits fm =
              if slot = NIL then
                some (setPrev out1 head
                  (cur.getD (cur.getD at_.toNat default).prev.toNat default).prev, head)
              else
                some (setPrev (setPrev out1 head
                  (cur.getD (cur.getD at_.toNat default).prev.toNat default).prev) slot head,
                  pending) := by
            unfold sortBranch
            rw [if_pos hbne, e]
            rfl
          have hsr' : Stk (nextOf cur) (prevOf cur)
              (cur.getD (cur.getD at_.toNat default).prev.toNat default).prev.toNat rest := hsr
          generalize (cur.getD (cur.getD at_.toNat default).prev.toNat default).prev = below
            at hbr hsr'
          rw [phase_even _ _ _ _ _ hodd, hbr, reduce_merge _ hodd hb0]
          have hrest : ∀ x, x ∈ flat rest → nextOf out1 x = nextOf cur x ∧
              prevOf out1 x = prevOf cur x ∧ x ≠ head.toNat := fun x hx =>
            ⟨nextOf_of_getD (hfr1 x (k2 x hx)), hP1 x, fun e => k2 x hx (by rw [e]; exact hh)⟩
          by_cases hs : slot = NIL
          · rw [if_pos hs]
            refine ⟨_, head, head.toNat, rfl, by simpa using hsz1, ?_, fun _ => rfl,
              fun hc => absurd hs hc, fun j hj => ?_, fun j hj _ => ?_⟩
            · refine ⟨hmne, run_congr _ _ (fun x _ => nextOf_setPrev _ _ _ _) hrun, ?_⟩
              rw [prevOf_setPrev _ hhl, if_pos rfl]
              refine stk_congr rest _ (fun x hx => ?_) hsr'
              obtain ⟨a1, a2, a3⟩ := hrest x hx
              rw [nextOf_setPrev, prevOf_setPrev _ hhl, if_neg a3]
              exact ⟨a1, a2⟩
            · rw [nextOf_setPrev]
              exact nextOf_of_getD (hfr1 j (fun hm => hj (k3 j hm)))
            · rw [getD_setPrev (fun e => hj (by rw [e]; exact hhf))]
              exact hfr1 j (fun hm => hj (k3 j hm))
          · rw [if_neg hs]
            obtain ⟨hl, hnin, hps⟩ := s2 hs
            have hsh : slot.toNat ≠ head.toNat := fun e => hnin (by rw [e]; exact hhf)
            have hl1 : slot.toNat < (setPrev out1 head below).size := by
              rw [setPrev_size, hsz1]
              exact hl
            refine ⟨_, pending, head.toNat, rfl, by simpa using hsz1, ?_,
              fun hc => absurd hc hs, fun _ => ⟨rfl, by rw [prevOf_setPrev _ hl1, if_pos rfl]⟩,
              fun j hj => ?_, fun j hj hsl => ?_⟩
            · refine ⟨hmne, run_congr _ _ (fun x _ => by
                rw [nextOf_setPrev, nextOf_setPrev]) hrun, ?_⟩
              rw [prevOf_setPrev _ hl1, if_neg hsh.symm, prevOf_setPrev _ hhl, if_pos rfl]
              refine stk_congr rest _ (fun x hx => ?_) hsr'
              obtain ⟨a1, a2, a3⟩ := hrest x hx
              have a4 : x ≠ slot.toNat := fun e => hnin (by rw [← e]; exact k4 x hx)
              rw [nextOf_setPrev, nextOf_setPrev, prevOf_setPrev _ hl1, if_neg a4,
                prevOf_setPrev _ hhl, if_neg a3]
              exact ⟨a1, a2⟩
            · rw [nextOf_setPrev, nextOf_setPrev]
              exact nextOf_of_getD (hfr1 j (fun hm => hj (k3 j hm)))
            · have hjs : j ≠ slot.toNat := by
                rcases hsl with e | e
                · exact absurd e hs
                · exact e
              rw [getD_setPrev hjs, getD_setPrev (fun e => hj (by rw [e]; exact hhf))]
              exact hfr1 j (fun hm => hj (k3 j hm))

/-! ## The first loop of `list_sort` -/

/-- One iteration of the first loop of `list_sort`. -/
theorem sort_loop1_eq (cur : Array Link) (keys : Array UInt64) (list pending count : UInt32)
    (fuel : Nat) :
    list_sort.loop1 cur keys list pending count (fuel + 1) =
      if list ≠ NIL then
        (sortPhase cur keys pending NIL pending count fuel fuel).bind fun r =>
          list_sort.loop1 (setNext (setPrev r.1 list r.2) list NIL) keys
            (r.1.getD list.toNat default).next list (count + 1) fuel
      else some (cur, list, pending, count) := by
  rw [list_sort.loop1]
  by_cases h : list = NIL
  · simp [h]
  · have hc : (list != NIL) = true := by simpa using h
    rw [if_pos hc, if_pos h]
    unfold sortPhase sortBranch
    simp only [bind, Option.bind, pure]
    generalize list_sort.loop2 cur NIL pending count fuel = r2
    cases r2 with
    | none => rfl
    | some r =>
      obtain ⟨slot, at_, bits⟩ := r
      dsimp only
      by_cases hb : bits = 0
      · have hb' : ¬((bits != (0 : UInt32)) = true) := by simp [hb]
        rw [if_neg hb', if_neg (fun hc => hc hb)]
        rfl
      · have hb' : (bits != (0 : UInt32)) = true := by simpa using hb
        rw [if_pos hb', if_pos hb]
        generalize list_merge_runs cur keys (cur.getD at_.toNat default).prev at_ fuel = rm
        cases rm with
        | none => rfl
        | some m =>
          obtain ⟨head, out⟩ := m
          dsimp only
          by_cases hs : slot = NIL
          · have hs' : (slot == NIL) = true := by simpa using hs
            rw [if_pos hs', if_pos hs]
            rfl
          · have hs' : ¬((slot == NIL) = true) := by simpa using hs
            rw [if_neg hs', if_neg hs]
            rfl

theorem push_facts {x : Nat} {F R todo : List Nat} (hp : R.Perm F)
    (hnd : (F ++ x :: todo).Nodup) :
    ((R ++ [x]) ++ todo).Nodup ∧ (∀ z, z ∈ (R ++ [x]) ++ todo → z ∈ F ++ x :: todo) ∧
      x ∉ F ∧ x ∉ todo ∧ (∀ z, z ∈ todo → z ∉ F) ∧ (∀ z, z ∈ R → z ≠ x) := by
  have hm : ∀ z, z ∈ R ↔ z ∈ F := fun z => hp.mem_iff
  have hndR : R.Nodup := hp.nodup_iff.mpr (List.nodup_append.mp hnd).1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> hooks_tac

/-- **The first loop of `list_sort`.** From a NIL-terminated run `todo` at
`list` and the pending runs `rs` stacked from `pending`, with the count
equal to the number of elements already taken and its number of binary
digits equal to the number of pending runs: the loop returns with the
stack `feed todo` and changes no hook outside `M`. -/
theorem sort_loop1 (links : Array Link) (keys : Array UInt64) (M : List Nat)
    (hsz : links.size < 4294967296) (hM : ∀ x, x ∈ M → x < links.size) :
    ∀ (todo : List Nat) (rs : List (List Nat)) (cur : Array Link) (list pending count : UInt32)
      (fuel : Nat),
    cur.size = links.size → (∀ j, j ∉ M → cur.getD j default = links.getD j default) →
    (∀ x, x ∈ flat rs ++ todo → x ∈ M) → (flat rs ++ todo).Nodup →
    Run (nextOf cur) list.toNat todo → Stk (nextOf cur) (prevOf cur) pending.toNat rs →
    count.toNat = (flat rs).length → Depth (flat rs).length rs.length →
    (flat rs).length + 2 * todo.length + 2 ≤ fuel →
    ∃ out pend' cnt', list_sort.loop1 cur keys list pending count fuel =
        some (out, NIL, pend', cnt') ∧
      out.size = links.size ∧ (∀ j, j ∉ M → out.getD j default = links.getD j default) ∧
      Stk (nextOf out) (prevOf out) pend'.toNat (feed (keyOf keys) todo (flat rs).length rs) := by
  intro todo
  induction todo with
  | nil =>
    intro rs cur list pending count fuel hsize hframe hsub hnd hrun hstk hcnt hdep hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hl : list = NIL := UInt32.toNat_inj.mp hrun
    rw [sort_loop1_eq, if_neg (fun hc => hc hl), hl]
    exact ⟨cur, pending, count, rfl, hsize, hframe, hstk⟩
  | cons x todo ih =>
    intro rs cur list pending count fuel hsize hframe hsub hnd hrun hstk hcnt hdep hf
    simp only [List.length_cons] at hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hlx : list.toNat = x := hrun.1
    have hxM : x ∈ M := hsub x (by simp)
    have hxl : x < cur.size := by rw [hsize]; exact hM x hxM
    have hszc : cur.size < 4294967296 := by rw [hsize]; exact hsz
    have hl : list ≠ NIL := ne_NIL (hlx ▸ hxl) hszc
    have hperm := reduce_perm (keyOf keys) rs (flat rs).length
    obtain ⟨p1, p2, p3, p4, p5, p6⟩ := push_facts hperm hnd
    have hlen := length_le_of_bounded links.size (flat rs ++ x :: todo) hnd
      (fun j hj => hM j (hsub j hj))
    simp only [List.length_append, List.length_cons] at hlen
    have hk := depth_le hdep
    obtain ⟨out1, pend1, p', e, hsz1, hstk1, h1, _, hN1, hG1⟩ :=
      phase_spec keys pending f rs cur NIL pending count f hszc (List.nodup_append.mp hnd).1
        (fun z hz => by rw [hsize]; exact hM z (hsub z (List.mem_append_left _ hz))) hstk
        (by rw [hcnt]; exact hdep.1) (by omega) (by omega) (Or.inl ⟨rfl, rfl⟩)
    have hp1 : pend1.toNat = p' := h1 rfl
    rw [hcnt] at hstk1
    have hxl1 : list.toNat < out1.size := by rw [hsz1, hlx]; exact hxl
    have hxl2 : list.toNat < (setPrev out1 list pend1).size := by simpa using hxl1
    have hN2 : ∀ j, nextOf (setNext (setPrev out1 list pend1) list NIL) j =
        if j = x then nilN else nextOf out1 j := by
      intro j
      rw [nextOf_setNext _ hxl2, nextOf_setPrev, hlx, NIL_toNat]
    have hP2 : ∀ j, prevOf (setNext (setPrev out1 list pend1) list NIL) j =
        if j = x then p' else prevOf out1 j := by
      intro j
      rw [prevOf_setNext, prevOf_setPrev _ hxl1, hlx, hp1]
    have hc1 : (count + 1).toNat = count.toNat + 1 := by
      have h1 : (1 : UInt32).toNat = 1 := rfl
      rw [UInt32.toNat_add, h1]
      exact Nat.mod_eq_of_lt (by omega)
    have hfl : (flat ([x] :: reduce (keyOf keys) (flat rs).length rs)).length =
        (flat rs).length + 1 := by
      show (flat (reduce (keyOf keys) (flat rs).length rs) ++ [x]).length = _
      rw [List.length_append, hperm.length_eq]
      rfl
    obtain ⟨out, pend', cnt', e2, hsz2, hfr2, hstk2⟩ :=
      ih ([x] :: reduce (keyOf keys) (flat rs).length rs)
        (setNext (setPrev out1 list pend1) list NIL)
        (out1.getD list.toNat default).next list (count + 1) f
        (by simpa using hsz1.trans hsize)
        (fun j hj => by
          have hjx : j ≠ list.toNat := fun e => hj (by rw [e, hlx]; exact hxM)
          rw [getD_setNext hjx, getD_setPrev hjx,
            hG1 j (fun hm => hj (hsub j (List.mem_append_left _ hm))) (Or.inl rfl)]
          exact hframe j hj)
        (fun z hz => hsub z (p2 z hz)) p1
        (by
          rw [getD_next, hlx, hN1 x p3]
          refine run_congr todo _ (fun z hz => ?_) hrun.2
          rw [hN2, if_neg (fun e => p4 (by rw [← e]; exact hz)), hN1 z (p5 z hz)])
        (by
          refine ⟨by simp, ⟨hlx, by rw [hN2, if_pos rfl]; rfl⟩, ?_⟩
          rw [hlx, hP2, if_pos rfl]
          refine stk_congr _ _ (fun z hz => ?_) hstk1
          rw [hN2, hP2, if_neg (p6 z hz), if_neg (p6 z hz)]
          exact ⟨rfl, rfl⟩)
        (by rw [hc1, hcnt, hfl])
        (depth_push (keyOf keys) hdep x)
        (by rw [hfl]; omega)
    refine ⟨out, pend', cnt', ?_, hsz2, hfr2, ?_⟩
    · rw [sort_loop1_eq, if_pos hl, e]
      exact e2
    · rw [hfl] at hstk2
      exact hstk2

/-! ## The second loop: merging the pending runs -/

/-- One iteration of the second loop of `list_sort`. -/
theorem sort_loop3_eq (cur : Array Link) (keys : Array UInt64) (run rest : UInt32) (fuel : Nat) :
    list_sort.loop3 cur keys run rest (fuel + 1) =
      if rest ≠ NIL then
        (list_merge_runs cur keys rest run fuel).bind fun r =>
          list_sort.loop3 r.2 keys r.1 (cur.getD rest.toNat default).prev fuel
      else some (cur, run, rest) := by
  rw [list_sort.loop3]
  by_cases h : rest = NIL
  · simp [h]
  · have hc : (rest != NIL) = true := by simpa using h
    rw [if_pos hc, if_pos h]
    simp only [bind, Option.bind]

theorem collapse_facts {r acc F m : List Nat} (h : ((F ++ r) ++ acc).Nodup)
    (hm : m.Perm (r ++ acc)) :
    (r ++ acc).Nodup ∧ (F ++ m).Nodup ∧ (∀ z, z ∈ F ++ m → z ∈ (F ++ r) ++ acc) ∧
      (∀ z, z ∈ F → z ∉ r ++ acc) ∧ (∀ z, z ∈ r ++ acc → z ∈ (F ++ r) ++ acc) := by
  have h1 : (r ++ acc).Nodup := by hooks_tac
  have hndm : m.Nodup := hm.nodup_iff.mpr h1
  have hmm : ∀ z, z ∈ m ↔ z ∈ r ++ acc := fun z => hm.mem_iff
  refine ⟨h1, ?_, ?_, ?_, ?_⟩ <;> hooks_tac

/-- A stack has at most as many runs as hooks: no run is empty. -/
theorem stk_length {N P : Nat → Nat} : ∀ (rs : List (List Nat)) (p : Nat), Stk N P p rs →
    rs.length ≤ (flat rs).length := by
  intro rs
  induction rs with
  | nil => intro _ _; exact Nat.le_refl _
  | cons r rs ih =>
    intro p h
    have h1 := ih _ h.2.2
    have h2 : 0 < r.length := List.length_pos_iff.mpr h.1
    have h3 : (flat (r :: rs)).length = (flat rs).length + r.length := List.length_append
    simp only [List.length_cons]
    omega

/-- **The second loop of `list_sort`.** The pending runs are merged into
the newest one, oldest last, each older run first in its merge. -/
theorem sort_loop3 (keys : Array UInt64) (H : List Nat) :
    ∀ (rs : List (List Nat)) (acc : List Nat) (cur : Array Link) (run rest : UInt32) (fuel : Nat),
    cur.size < 4294967296 → (flat rs ++ acc).Nodup → (∀ x, x ∈ flat rs ++ acc → x ∈ H) →
    (∀ x, x ∈ H → x < cur.size) → acc ≠ [] →
    Run (nextOf cur) run.toNat acc → Stk (nextOf cur) (prevOf cur) rest.toNat rs →
    (flat rs).length + acc.length + rs.length + 1 ≤ fuel →
    ∃ out run', list_sort.loop3 cur keys run rest fuel = some (out, run', NIL) ∧
      out.size = cur.size ∧
      Run (nextOf out) run'.toNat
        (rs.foldl (fun run older => merge (keyOf keys) older run) acc) ∧
      ∀ j, j ∉ H → out.getD j default = cur.getD j default := by
  intro rs
  induction rs with
  | nil =>
    intro acc cur run rest fuel hsz hnd hsub hlt hacc hrun hstk hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hr : rest = NIL := UInt32.toNat_inj.mp hstk
    rw [sort_loop3_eq, if_neg (fun hc => hc hr), hr]
    exact ⟨cur, run, rfl, rfl, hrun, fun _ _ => rfl⟩
  | cons r rs ih =>
    intro acc cur run rest fuel hsz hnd hsub hlt hacc hrun hstk hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    obtain ⟨hne, hrr, hs'⟩ := hstk
    have hfl : (flat (r :: rs)).length = (flat rs).length + r.length := List.length_append
    simp only [List.length_cons] at hf
    have hperm := merge_perm (keyOf keys) r acc
    have hml : (merge (keyOf keys) r acc).length = r.length + acc.length := by
      rw [hperm.length_eq, List.length_append]
    obtain ⟨c1, c2, c3, c4, c5⟩ := collapse_facts (F := flat rs) hnd hperm
    have hrl : rest.toNat < cur.size :=
      hlt _ (hsub _ (c5 _ (List.mem_append_left _ (run_mem hrr hne))))
    have hrN : rest ≠ NIL := ne_NIL hrl hsz
    obtain ⟨out1, head, e, hsz1, hrun1, hP1, hfr1⟩ :=
      merge_runs_spec keys hsz hne hacc hrr hrun c1 (fun x hx => hlt x (hsub x (c5 x hx))) f
        (by omega)
    obtain ⟨out, run', e2, hsz2, hrun2, hfr2⟩ :=
      ih (merge (keyOf keys) r acc) out1 head (cur.getD rest.toNat default).prev f
        (by rw [hsz1]; exact hsz) c2 (fun x hx => hsub x (c3 x hx))
        (fun x hx => by rw [hsz1]; exact hlt x hx) (merge_ne_nil _ _ hne) hrun1
        (stk_congr rs _ (fun z hz => ⟨nextOf_of_getD (hfr1 z (c4 z hz)), hP1 z⟩) hs')
        (by omega)
    refine ⟨out, run', ?_, hsz2.trans hsz1, hrun2, fun j hj => ?_⟩
    · rw [sort_loop3_eq, if_pos hrN, e]
      exact e2
    · rw [hfr2 j hj]
      exact hfr1 j (fun hm => hj (hsub j (c5 j hm)))

/-! ## The third loop: rebuilding the `prev` links -/

/-- One iteration of the third loop of `list_sort`. -/
theorem sort_loop4_eq (cur : Array Link) (tail i : UInt32) (fuel : Nat) :
    list_sort.loop4 cur tail i (fuel + 1) =
      if i ≠ NIL then
        list_sort.loop4 (link2 cur tail i) i ((link2 cur tail i).getD i.toNat default).next fuel
      else some (cur, tail, i) := by
  rw [list_sort.loop4]
  by_cases h : i = NIL
  · simp [h]
  · have hc : (i != NIL) = true := by simpa using h
    rw [if_pos hc, if_pos h]
    rfl

theorem rebuild_facts {s x : Nat} {dn rest : List Nat} (h : (s :: dn ++ x :: rest).Nodup) :
    (s :: dn).Nodup ∧ x ∉ s :: dn ∧ (s :: (dn ++ [x]) ++ rest).Nodup ∧
      (∀ z, z ∈ s :: (dn ++ [x]) ++ rest → z ∈ s :: dn ++ x :: rest) ∧
      (∀ z, z ∈ rest → z ∉ s :: dn) ∧ (∀ z, z ∈ s :: dn → z ∈ s :: dn ++ x :: rest) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> hooks_tac

/-- **The third loop of `list_sort`.** The run is linked after the
sentinel in both directions. -/
theorem sort_loop4 (H : List Nat) (s : Nat) :
    ∀ (rest dn : List Nat) (cur : Array Link) (tail i : UInt32) (fuel : Nat),
    cur.size < 4294967296 → (s :: dn ++ rest).Nodup → (∀ x, x ∈ s :: dn ++ rest → x ∈ H) →
    (∀ x, x ∈ H → x < cur.size) →
    DChain (nextOf cur) (prevOf cur) s dn → tail.toNat = lastOf s dn →
    Run (nextOf cur) i.toNat rest → rest.length < fuel →
    ∃ out tail', list_sort.loop4 cur tail i fuel = some (out, tail', NIL) ∧
      out.size = cur.size ∧ DChain (nextOf out) (prevOf out) s (dn ++ rest) ∧
      tail'.toNat = lastOf s (dn ++ rest) ∧
      ∀ j, j ∉ H → out.getD j default = cur.getD j default := by
  intro rest
  induction rest with
  | nil =>
    intro dn cur tail i fuel hsz hnd hsub hlt hd ht hrun hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hi : i = NIL := UInt32.toNat_inj.mp hrun
    rw [sort_loop4_eq, if_neg (fun hc => hc hi), hi, List.append_nil]
    exact ⟨cur, tail, rfl, rfl, hd, ht, fun _ _ => rfl⟩
  | cons x rest ih =>
    intro dn cur tail i fuel hsz hnd hsub hlt hd ht hrun hf
    simp only [List.length_cons] at hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    obtain ⟨r1, r2, r3, r4, r5, r6⟩ := rebuild_facts hnd
    have hix : i.toNat = x := hrun.1
    have hxl : i.toNat < cur.size := by rw [hix]; exact hlt _ (hsub _ (by simp))
    have hiN : i ≠ NIL := ne_NIL hxl hsz
    have htm : tail.toNat ∈ s :: dn := ht ▸ lastOf_mem_cons s dn
    have htl : tail.toNat < cur.size := hlt _ (hsub _ (r6 _ htm))
    have hxt : x ≠ tail.toNat := fun e => r2 (by rw [e]; exact htm)
    have hN : ∀ j, nextOf (link2 cur tail i) j = if j = tail.toNat then x else nextOf cur j := by
      intro j
      rw [nextOf_link2 htl, hix]
    have hP : ∀ j, prevOf (link2 cur tail i) j = if j = x then tail.toNat else prevOf cur j := by
      intro j
      rw [prevOf_link2 hxl, hix]
    obtain ⟨out, tail', e, hsz2, hd2, ht2, hfr2⟩ :=
      ih (dn ++ [x]) (link2 cur tail i) i ((link2 cur tail i).getD i.toNat default).next f
        (by simpa using hsz) r3 (fun z hz => hsub z (r4 z hz))
        (fun z hz => by simpa using hlt z hz)
        (pre_step r1 r2 rfl (by rw [← ht]; exact hN) (by rw [← ht]; exact hP) hd)
        (by rw [lastOf_snoc, hix])
        (by
          rw [getD_next, hix, hN, if_neg hxt]
          refine run_congr rest _ (fun z hz => ?_) hrun.2
          rw [hN, if_neg (fun e => r5 z hz (by rw [e]; exact htm))])
        (by omega)
    refine ⟨out, tail', ?_, by simpa using hsz2, by simpa [List.append_assoc] using hd2,
      by simpa [List.append_assoc] using ht2, fun j hj => ?_⟩
    · rw [sort_loop4_eq, if_pos hiN]
      exact e
    · rw [hfr2 j hj]
      exact getD_link2 (fun e => hj (hsub _ (r6 _ (by rw [e]; exact htm))))
        (fun e => hj (hsub _ (by rw [e, hix]; simp)))

/-! ## `list_sort` -/

theorem list_sort_eq (links : Array Link) (keys : Array UInt64) (s : UInt32) (fuel : Nat) :
    list_sort links keys s fuel =
      if (links.getD s.toNat default).next ≠ s ∧
          (links.getD (links.getD s.toNat default).next.toNat default).next ≠ s then
        (list_sort.loop1 (setNext links (links.getD s.toNat default).prev NIL) keys
          (links.getD s.toNat default).next NIL 0 fuel).bind fun r1 =>
        (list_sort.loop3 r1.1 keys r1.2.2.1 (r1.1.getD r1.2.2.1.toNat default).prev fuel).bind
          fun r3 =>
        (list_sort.loop4 r3.1 s r3.2.1 fuel).bind fun r4 => some ((), link2 r4.1 r4.2.1 s)
      else some ((), links) := by
  unfold list_sort setNext
  dsimp only
  by_cases h : (links.getD s.toNat default).next ≠ s ∧
      (links.getD (links.getD s.toNat default).next.toNat default).next ≠ s
  · have hc : ((links.getD s.toNat default).next != s &&
        (links.getD (links.getD s.toNat default).next.toNat default).next != s) = true := by
      rw [Bool.and_eq_true]
      exact ⟨bne_iff_ne.mpr h.1, bne_iff_ne.mpr h.2⟩
    rw [if_pos hc, if_pos h]
    simp only [bind, Option.bind, pure]
    generalize list_sort.loop1 (links.setIfInBounds (links.getD s.toNat default).prev.toNat
      { (links.getD (links.getD s.toNat default).prev.toNat default) with next := NIL }) keys
      (links.getD s.toNat default).next NIL 0 fuel = r1
    cases r1 with
    | none => rfl
    | some v1 =>
      obtain ⟨l1, list, pend, cnt⟩ := v1
      dsimp only
      generalize list_sort.loop3 l1 keys pend (l1.getD pend.toNat default).prev fuel = r3
      cases r3 with
      | none => rfl
      | some v3 =>
        obtain ⟨l3, run, rest⟩ := v3
        dsimp only
        generalize list_sort.loop4 l3 s run fuel = r4
        cases r4 with
        | none => rfl
        | some v4 => rfl
  · have hc : ¬(((links.getD s.toNat default).next != s &&
        (links.getD (links.getD s.toNat default).next.toNat default).next != s) = true) := by
      intro hc
      rw [Bool.and_eq_true] at hc
      exact h ⟨bne_iff_ne.mp hc.1, bne_iff_ne.mp hc.2⟩
    rw [if_neg hc, if_neg h]
    rfl

theorem msort_nil (key : Nat → UInt64) : msort key [] = [] := rfl

theorem msort_singleton (key : Nat → UInt64) (x : Nat) : msort key [x] = [x] := by
  simp [msort, feed, reduce_nil, collapse]

/-- **`list_sort` on a list of two or more elements.** Of the `prev`
links only the sentinel's is read: for every hook array whose size fits
`u32`, every keys array and every list whose `next` walk from the
sentinel visits the in-range hooks `xs` (two or more) and returns, with
the sentinel's `prev` at the last of them, and fuel at least twice the
length plus two: the call returns an array in which the list satisfies
the invariant of one list for `msort key xs`, with every `prev` link of
the list rebuilt, and every hook outside the list is untouched. -/
theorem list_sort_repairs {links : Array Link} (hsz : links.size < 4294967296)
    (keys : Array UInt64) {s : UInt32} {xs : List Nat} (hs : s.toNat < links.size)
    (hl : ListAt links s.toNat xs) (hlt : ∀ x, x ∈ xs → x < links.size)
    (hp : prevOf links s.toNat = lastOf s.toNat xs) (h2 : 2 ≤ xs.length) (fuel : Nat)
    (hf : 2 * xs.length + 2 ≤ fuel) :
    ∃ out, list_sort links keys s fuel = some ((), out) ∧
      ValidAt out s.toNat (msort (keyOf keys) xs) ∧ out.size = links.size ∧
      ∀ j, j ∉ s.toNat :: xs → out.getD j default = links.getD j default := by
  obtain ⟨x, y, r, rfl⟩ : ∃ x y r, xs = x :: y :: r := by
    cases xs with
    | nil => simp at h2
    | cons x t =>
      cases t with
      | nil => simp at h2
      | cons y r => exact ⟨x, y, r, rfl⟩
  have hnds := IsList.nodup_cons hl
  -- The guard: the list has two or more elements.
  have hfx : (links.getD s.toNat default).next.toNat = x := hl.chain.1
  have hsy : (links.getD (links.getD s.toNat default).next.toNat default).next.toNat = y := by
    rw [hfx]
    exact hl.chain.2.1
  have hg1 : (links.getD s.toNat default).next ≠ s := by
    intro e
    rw [e] at hfx
    exact hl.fresh (by rw [hfx]; simp)
  have hg2 : (links.getD (links.getD s.toNat default).next.toNat default).next ≠ s := by
    intro e
    rw [e] at hsy
    exact hl.fresh (by rw [hsy]; simp)
  -- The cut.
  have hlm : lastOf s.toNat (x :: y :: r) ∈ x :: y :: r := lastOf_mem_cons x (y :: r)
  have hpl : (links.getD s.toNat default).prev.toNat = lastOf s.toNat (x :: y :: r) := hp
  have hll : (links.getD s.toNat default).prev.toNat < links.size := by
    rw [hpl]
    exact hlt _ hlm
  have hsl : s.toNat ≠ lastOf s.toNat (x :: y :: r) := fun e => hl.fresh (by rw [e]; exact hlm)
  have hN0 := nextOf_setNext (cur := links) NIL hll
  have hrun0 : Run (nextOf (setNext links (links.getD s.toNat default).prev NIL))
      (links.getD s.toNat default).next.toNat (x :: y :: r) := by
    have h1 := chain_run (N := nextOf (setNext links (links.getD s.toNat default).prev NIL))
      (x :: y :: r) s.toNat []
      (chain_congr hnds (fun z _ hne => by rw [hN0, if_neg (by rw [hpl]; exact hne)]) hl.chain)
      (by
        show nextOf _ (lastOf s.toNat (x :: y :: r)) = nilN
        rw [hN0, if_pos hpl.symm]
        rfl)
    rw [List.append_nil, hN0, if_neg (by rw [hpl]; exact hsl)] at h1
    exact h1
  -- The first loop.
  obtain ⟨out1, pend1, cnt1, e1, hsz1, hfr1, hstk1⟩ :=
    sort_loop1 links keys (x :: y :: r) hsz hlt (x :: y :: r) []
      (setNext links (links.getD s.toNat default).prev NIL) (links.getD s.toNat default).next
      NIL 0 fuel (setNext_size _ _ _)
      (fun j hj => getD_setNext (fun e => hj (by rw [e, hpl]; exact hlm)))
      (fun z hz => hz) hl.nodup hrun0 rfl rfl ⟨by decide, Or.inl rfl⟩
      (by
        show 0 + 2 * (x :: y :: r).length + 2 ≤ fuel
        omega)
  have hF : (flat (feed (keyOf keys) (x :: y :: r) 0 [])).Perm (x :: y :: r) :=
    feed_perm (keyOf keys) (x :: y :: r) 0 []
  have hstk1' : Stk (nextOf out1) (prevOf out1) pend1.toNat
      (feed (keyOf keys) (x :: y :: r) 0 []) := hstk1
  have hms : msort (keyOf keys) (x :: y :: r) =
      collapse (keyOf keys) (feed (keyOf keys) (x :: y :: r) 0 []) := rfl
  have hsl1 := stk_length _ _ hstk1'
  generalize feed (keyOf keys) (x :: y :: r) 0 [] = F at hF hstk1' hms hsl1
  have hFl := hF.length_eq
  cases F with
  | nil => simp [flat] at hFl
  | cons r0 rs0 =>
    obtain ⟨hne0, hrr0, hs0⟩ := hstk1'
    have hsz1' : out1.size < 4294967296 := by rw [hsz1]; exact hsz
    have hfl : (flat (r0 :: rs0)).length = (flat rs0).length + r0.length := List.length_append
    simp only [List.length_cons] at hsl1 hFl hf
    -- The second loop.
    obtain ⟨out3, run3, e3, hsz3, hrun3, hfr3⟩ :=
      sort_loop3 keys (x :: y :: r) rs0 r0 out1 pend1 (out1.getD pend1.toNat default).prev fuel
        hsz1' (hF.nodup_iff.mpr hl.nodup) (fun z hz => hF.mem_iff.mp hz)
        (fun z hz => by rw [hsz1]; exact hlt z hz) hne0 hrr0 hs0 (by omega)
    have hrun3' : Run (nextOf out3) run3.toNat (msort (keyOf keys) (x :: y :: r)) := by
      rw [hms]
      exact hrun3
    have hmp := msort_perm (keyOf keys) (x :: y :: r)
    have hmm : ∀ z, z ∈ msort (keyOf keys) (x :: y :: r) ↔ z ∈ x :: y :: r := fun z => hmp.mem_iff
    have hmnd : (s.toNat :: msort (keyOf keys) (x :: y :: r)).Nodup :=
      List.nodup_cons.mpr ⟨fun hm => hl.fresh ((hmm _).mp hm), hmp.nodup_iff.mpr hl.nodup⟩
    have hsz3' : out3.size < 4294967296 := by rw [hsz3]; exact hsz1'
    have hH : ∀ z, z ∈ s.toNat :: x :: y :: r → z < out3.size := by
      intro z hz
      rw [hsz3, hsz1]
      rcases List.mem_cons.mp hz with e | e
      · exact e ▸ hs
      · exact hlt z e
    have hmH : ∀ z, z ∈ s.toNat :: msort (keyOf keys) (x :: y :: r) →
        z ∈ s.toNat :: x :: y :: r := by
      intro z hz
      rcases List.mem_cons.mp hz with e | e
      · rw [e]
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ ((hmm z).mp e)
    -- The third loop.
    obtain ⟨out4, tail4, e4, hsz4, hd4, ht4, hfr4⟩ :=
      sort_loop4 (s.toNat :: x :: y :: r) s.toNat (msort (keyOf keys) (x :: y :: r)) [] out3 s
        run3 fuel hsz3' hmnd hmH hH trivial rfl hrun3'
        (by rw [hmp.length_eq]; simp only [List.length_cons]; omega)
    rw [List.nil_append] at hd4 ht4
    have htm : tail4.toNat ∈ s.toNat :: msort (keyOf keys) (x :: y :: r) :=
      ht4 ▸ lastOf_mem_cons _ _
    have htH := hmH _ htm
    have hsl4 : s.toNat < out4.size := by rw [hsz4]; exact hH _ List.mem_cons_self
    have htl4 : tail4.toNat < out4.size := by rw [hsz4]; exact hH _ htH
    have hNf := nextOf_link2 (cur := out4) (t := tail4) (x := s) htl4
    have hPf := prevOf_link2 (cur := out4) (t := tail4) (x := s) hsl4
    have hdf : DChain (nextOf (link2 out4 tail4 s)) (prevOf (link2 out4 tail4 s)) s.toNat
        (msort (keyOf keys) (x :: y :: r) ++ [s.toNat]) := by
      refine (dchain_append _ _ _ s.toNat s.toNat []).mpr ⟨dchain_congr _ s.toNat hmnd
        (fun z hz hne => ?_) (fun z hz => ?_) hd4, ?_, ?_, trivial⟩
      · rw [hNf, if_neg (by rw [ht4]; exact hne)]
      · rw [hPf, if_neg (fun e => (List.nodup_cons.mp hmnd).1 (by rw [← e]; exact hz))]
      · rw [hNf, if_pos ht4.symm]
      · rw [hPf, if_pos rfl, ht4]
    refine ⟨link2 out4 tail4 s, ?_, validAt_of_dchain (by simpa using hsl4) hdf hmnd
      (fun z hz => ?_), ?_, fun j hj => ?_⟩
    · rw [list_sort_eq, if_pos ⟨hg1, hg2⟩, e1]
      show (list_sort.loop3 out1 keys pend1 (out1.getD pend1.toNat default).prev fuel).bind _ = _
      rw [e3]
      show (list_sort.loop4 out3 s run3 fuel).bind _ = _
      rw [e4]
      rfl
    · have := hH z (hmH z (List.mem_cons_of_mem _ hz))
      rw [← hsz4] at this
      simpa using this
    · rw [link2_size, hsz4, hsz3, hsz1]
    · have h1 : j ≠ tail4.toNat := fun e => hj (by rw [e]; exact htH)
      have h2 : j ≠ s.toNat := fun e => hj (by rw [e]; exact List.mem_cons_self)
      rw [getD_link2 h1 h2, hfr4 j hj, hfr3 j (fun hm => hj (List.mem_cons_of_mem _ hm)),
        hfr1 j (fun hm => hj (List.mem_cons_of_mem _ hm))]

/-- **`list_sort` is the stable sort.** For every hook array whose size
fits `u32`, every keys array and every list that satisfies the invariant
of one list (`ValidAt`) for `xs`, with fuel at least twice the length plus
two: the call returns an array in which the list satisfies the invariant
for `msort key xs`, which is sorted by key (`msort_sorted`), a permutation
of `xs` (`msort_perm`) and keeps the order of the elements of every key
(`msort_stable`); every hook outside the list is untouched. -/
theorem list_sort_spec {links : Array Link} (hsz : links.size < 4294967296)
    (keys : Array UInt64) {s : UInt32} {xs : List Nat} (hv : ValidAt links s.toNat xs)
    (fuel : Nat) (hf : 2 * xs.length + 2 ≤ fuel) :
    ∃ out, list_sort links keys s fuel = some ((), out) ∧
      ValidAt out s.toNat (msort (keyOf keys) xs) ∧ out.size = links.size ∧
      ∀ j, j ∉ s.toNat :: xs → out.getD j default = links.getD j default := by
  by_cases h2 : 2 ≤ xs.length
  · have hp : prevOf links s.toNat = lastOf s.toNat xs := by
      have := hv.prev_next (lastOf s.toNat xs) (lastOf_mem_cons _ _)
      rw [hv.list.close] at this
      exact this
    exact list_sort_repairs hsz keys hv.s_lt hv.list hv.lt hp h2 fuel hf
  · refine ⟨links, ?_, ?_, rfl, fun _ _ => rfl⟩
    · rw [list_sort_eq, if_neg]
      intro hc
      cases xs with
      | nil => exact hc.1 (UInt32.toNat_inj.mp (isList_nil.mp hv.list))
      | cons x t =>
        cases t with
        | nil =>
          have hfx : (links.getD s.toNat default).next.toNat = x := hv.list.chain.1
          have hsx : (links.getD (links.getD s.toNat default).next.toNat default).next.toNat =
              s.toNat := by
            rw [hfx]
            exact hv.list.close
          exact hc.2 (UInt32.toNat_inj.mp hsx)
        | cons y r => simp at h2
    · cases xs with
      | nil => exact hv
      | cons x t =>
        cases t with
        | nil =>
          rw [msort_singleton]
          exact hv
        | cons y r => simp at h2

/-- The sorted, stable, permutation form of `list_sort_spec`. -/
theorem list_sort_sorted_stable {links : Array Link} (hsz : links.size < 4294967296)
    (keys : Array UInt64) {s : UInt32} {xs : List Nat} (hv : ValidAt links s.toNat xs)
    (fuel : Nat) (hf : 2 * xs.length + 2 ≤ fuel) :
    ∃ out ys, list_sort links keys s fuel = some ((), out) ∧ ValidAt out s.toNat ys ∧
      Sorted (keyOf keys) ys ∧ ys.Perm xs ∧
      (∀ k, byKey (keyOf keys) k ys = byKey (keyOf keys) k xs) ∧ out.size = links.size ∧
      ∀ j, j ∉ s.toNat :: xs → out.getD j default = links.getD j default := by
  obtain ⟨out, e, hv', hsize, hframe⟩ := list_sort_spec hsz keys hv fuel hf
  exact ⟨out, _, e, hv', msort_sorted _ xs, msort_perm _ xs, msort_stable _ xs, hsize, hframe⟩

/-- **`list_sort` on a ring structure.** The result is a ring structure,
the list denotes the stable sort of its sequence, and every list with a
sentinel outside the list denotes what it did. -/
theorem list_sort_refines {links : Array Link} (h : Ring links) (keys : Array UInt64)
    {s : UInt32} {xs : List Nat} (hs : s.toNat < links.size) (hl : ListAt links s.toNat xs)
    (fuel : Nat) (hf : 2 * xs.length + 2 ≤ fuel) :
    ∃ out, list_sort links keys s fuel = some ((), out) ∧ Ring out ∧
      ListAt out s.toNat (msort (keyOf keys) xs) ∧
      ∀ t zs, ListAt links t zs → t ∉ s.toNat :: xs → ListAt out t zs := by
  have hv := validAt_of_ring h hs hl
  obtain ⟨out, e, hv', hsize, hframe⟩ := list_sort_spec h.size_lt keys hv fuel hf
  have hmm : ∀ z, z ∈ s.toNat :: msort (keyOf keys) xs ↔ z ∈ s.toNat :: xs := by
    intro z
    simp only [List.mem_cons, mem_msort]
  have hclosed : ∀ x, x ∈ s.toNat :: xs →
      nextOf links x ∈ s.toNat :: xs ∧ prevOf links x ∈ s.toNat :: xs :=
    fun x hx => ⟨hl.next_mem hx, (hl.prev_mem hv.prev_next hx).1⟩
  have hN : ∀ j, j ∉ s.toNat :: xs → nextOf out j = nextOf links j :=
    fun j hj => nextOf_of_getD (hframe j hj)
  have hP : ∀ j, j ∉ s.toNat :: xs → prevOf out j = prevOf links j :=
    fun j hj => prevOf_of_getD (hframe j hj)
  refine ⟨out, e, ⟨by rw [hsize]; exact h.size_lt, ?_⟩, hv'.list, fun t zs ht hne => ?_⟩
  · rw [hsize]
    refine wf_local h.wf hclosed (fun j hj => ⟨hN j hj, hP j hj⟩) (fun x hx => ?_)
      (fun x hx => ListAt.lt h hl hs x hx)
    have hx' := (hmm x).mpr hx
    have hpm := hv'.list.prev_mem hv'.prev_next hx'
    exact ⟨(hmm _).mp (hv'.list.next_mem hx'), (hmm _).mp hpm.1, hv'.prev_next x hx', hpm.2⟩
  · refine isList_frame (fun x hx => ?_) ht
    exact hN x (fun hm => hne (ht.sentinel_mem (fun y hy => (hclosed y hy).1) hx hm))

/-! ## The sentinel's `prev` must be the last element: needed and not checked -/

/-- The list with sentinel 0 and sequence 1, 2 whose `next` links are a
ring but whose sentinel has `prev` 1 instead of 2: the call returns
without a trap and the list is left with the single element 1; hook 2 is
in no list and still links to the sentinel. Evaluated by the kernel. -/
theorem sort_stale_prev_drops :
    list_sort #[⟨1, 1⟩, ⟨2, 0⟩, ⟨0, 1⟩] #[0, 0, 0] 0 10 =
      some ((), #[⟨1, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩]) := by
  decide

/-- A list of one element whose `prev` link is wrong is returned as it
is: with fewer than two elements the call stores nothing. Evaluated by
the kernel. -/
theorem sort_single_keeps_prev :
    list_sort #[⟨1, 1⟩, ⟨0, 1⟩] #[0, 0] 0 10 = some ((), #[⟨1, 1⟩, ⟨0, 1⟩]) := by
  decide

end Oak.Stdlib.Intrusive.ListSort
