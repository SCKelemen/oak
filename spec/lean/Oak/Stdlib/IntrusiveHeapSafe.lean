import Oak.Stdlib.IntrusiveHeapBuild
import Oak.Stdlib.IntrusiveHeapHashLaws

/-!
# Oak.Stdlib.IntrusiveHeapSafe — safe mode on a heap; the unchecked preconditions

- `heap_try_push_heap`, `heap_try_pop_heap`, `heap_try_erase_heap`,
  `heap_try_update_heap`: on a `Heap` whose array sizes fit `u32`, for
  every element index, the safe-mode form returns with fuel 32, the result
  is a `Heap`, and it is exactly one of the stated cases: an error with
  both arrays unchanged, or `Ok` with the effect of the normal-mode form.
  Nothing is assumed about the argument.
- Witnesses, evaluated by the kernel on the extraction, that each
  precondition of the normal-mode forms is needed and not checked:
  `decrease_key_larger_rejected`, `erase_absent_stuck`,
  `erase_empty_wraps`, `update_absent_stuck`,
  `decrease_key_absent_rejected`, `push_present_rejected`,
  `build_duplicate_rejected`.
-/

namespace Oak.Stdlib.Intrusive.Heap

open Oak.Stdlib.Intrusive

/-! ## Safe mode on a heap -/

theorem size_u32 {n : Nat} (h : n < 4294967296) : n.toUInt32.toNat = n := by
  simp [Nat.toUInt32]; omega

/-- `heap_try_push` on a heap, for every element index: out of range, in
the heap already and no room are reported with both arrays unchanged;
otherwise the element is pushed. -/
theorem heap_try_push_heap {slots : Array HeapSlot} {pos : Array UInt32} (i : UInt32)
    (key : UInt64) {fuel : Nat} (h : Heap slots pos) (hs : slots.size < 4294967296)
    (hp : pos.size < 4294967296) (hf : 32 ≤ fuel) :
    ∃ r slots' pos', heap_try_push slots pos i key fuel = some (r, slots', pos') ∧
      Heap slots' pos' ∧
      (pos.size ≤ i.toNat → r = .Err .OutOfBounds ∧ slots' = slots ∧ pos' = pos) ∧
      (i.toNat < pos.size → val slots pos i.toNat ≠ none →
        r = .Err .AlreadyLinked ∧ slots' = slots ∧ pos' = pos) ∧
      (i.toNat < pos.size → val slots pos i.toNat = none → slots.size ≤ size slots + 1 →
        r = .Err .Full ∧ slots' = slots ∧ pos' = pos) ∧
      (i.toNat < pos.size → val slots pos i.toNat = none → size slots + 1 < slots.size →
        r = .Ok i ∧ size slots' = size slots + 1 ∧
        ∀ j, val slots' pos' j = if j = i.toNat then some key else val slots pos j) := by
  have hcap := h.cap
  have hs0 : slots.size.toUInt32 ≠ 0 := by
    intro c
    have := (eq_zero_iff _).mp c
    rw [size_u32 hs] at this
    omega
  have hvz : val slots pos i.toNat = none ↔ Pn pos i.toNat = 0 := by
    unfold val view
    by_cases h0 : Pn pos i.toNat = 0
    · simp [h0]
    · simp [h0]
  by_cases hi : pos.size ≤ i.toNat
  · exact ⟨_, _, _, heap_try_push_out_of_bounds hp key hi fuel, h, fun _ => ⟨rfl, rfl, rfl⟩,
      fun c => by omega, fun c => by omega, fun c => by omega⟩
  · have hi' : i.toNat < pos.size := by omega
    by_cases h0 : Pn pos i.toNat = 0
    · have hv := hvz.mpr h0
      have hz : pos.getD i.toNat 0 = 0 := (eq_zero_iff _).mpr h0
      by_cases hroom : slots.size ≤ size slots + 1
      · have hfull : (slots.getD 0 default).node + 1 ≥ slots.size.toUInt32 := by
          rw [ge_iff_le, UInt32.le_iff_toNat_le, size_u32 hs, add1 _ (by show size slots + 1 < _; omega)]
          exact hroom
        exact ⟨_, _, _, heap_try_push_full hp key hi' hs0 hz hfull fuel, h, fun c => by omega,
          fun _ c => absurd hv c, fun _ _ _ => ⟨rfl, rfl, rfl⟩, fun _ _ c => by omega⟩
      · have hroom' : size slots + 1 < slots.size := by omega
        obtain ⟨s', p', e, hh, es, _, _, hvv⟩ := heap_push_spec (key := key) h h0 hi' hroom'
          (by omega) hf
        have c1 : ¬ ((decide (i >= (pos.size.toUInt32))) || ((slots.size.toUInt32) == (0 : UInt32)))
            = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or]
          exact ⟨by rw [pos_ge_size hp]; omega, hs0⟩
        have c2 : ¬ ((pos.getD i.toNat (0 : UInt32)) != (0 : UInt32)) = true := by
          rw [bne_iff_ne]; exact fun c => c hz
        have c3 : ¬ (decide (((slots.getD 0 (default : HeapSlot)).node + (1 : UInt32))
            >= (slots.size.toUInt32))) = true := by
          simp only [decide_eq_true_eq, ge_iff_le, UInt32.le_iff_toNat_le]
          rw [size_u32 hs, add1 _ (by show size slots + 1 < _; omega)]
          exact hroom
        refine ⟨.Ok i, s', p', ?_, hh, fun c => by omega, fun _ c => absurd hv c,
          fun _ _ c => by omega, fun _ _ _ => ⟨rfl, es, hvv⟩⟩
        unfold heap_try_push
        rw [if_neg c1, if_neg c2, if_neg c3]
        simp only [e, bind, Option.bind, pure]
    · have hv : val slots pos i.toNat ≠ none := fun c => h0 (hvz.mp c)
      have hz : pos.getD i.toNat 0 ≠ 0 := fun c => h0 ((eq_zero_iff _).mp c)
      exact ⟨_, _, _, heap_try_push_already_linked hp key hi' hs0 hz fuel, h, fun c => by omega,
        fun _ _ => ⟨rfl, rfl, rfl⟩, fun _ c => absurd c hv, fun _ c => absurd c hv⟩

/-- `heap_try_pop` on a heap: `Empty` with both arrays unchanged on an
empty heap, otherwise `Ok` of the element `heap_pop` removes. -/
theorem heap_try_pop_heap {slots : Array HeapSlot} {pos : Array UInt32} {fuel : Nat}
    (h : Heap slots pos) (hs : slots.size < 4294967296) (hp : pos.size < 4294967296)
    (hf : 32 ≤ fuel) :
    ∃ r slots' pos', heap_try_pop slots pos fuel = some (r, slots', pos') ∧
      Heap slots' pos' ∧
      (size slots = 0 → r = .Err .Empty ∧ slots' = slots ∧ pos' = pos) ∧
      (size slots ≠ 0 → r = .Ok (slots.getD 1 (default : HeapSlot)).node ∧
        size slots' = size slots - 1 ∧
        val slots pos (Nd slots 1) = some (K slots 1) ∧
        (∀ j k, val slots pos j = some k → K slots 1 ≤ k) ∧
        ∀ j, val slots' pos' j = if j = Nd slots 1 then none else val slots pos j) := by
  have hcap := h.cap
  have c1 : ¬ ((slots.size.toUInt32) == (0 : UInt32)) = true := by
    rw [beq_iff_eq]
    intro c
    have := (eq_zero_iff _).mp c
    rw [size_u32 hs] at this
    omega
  unfold heap_try_pop
  rw [if_neg c1]
  by_cases hz : size slots = 0
  · rw [heap_pop_empty pos hz fuel]
    exact ⟨_, _, _, rfl, h, fun _ => ⟨rfl, rfl, rfl⟩, fun c => absurd hz c⟩
  · obtain ⟨s', p', e, hh, es, _, _, vtop, hmin, hv⟩ := heap_pop_spec h hz hf
    have hnil : ¬ ((slots.getD 1 (default : HeapSlot)).node == NIL) = true := by
      rw [beq_iff_eq]
      intro c
      have s1 := h.links.slot 1 (Nat.le_refl _) (by omega)
      have hlt : Nd slots 1 < pos.size := Pn_lt (by omega)
      have : Nd slots 1 = 4294967295 := congrArg UInt32.toNat c
      omega
    simp only [e, bind, Option.bind, pure]
    rw [if_neg hnil]
    exact ⟨_, _, _, rfl, hh, fun c => absurd c hz, fun _ => ⟨rfl, es, vtop, hmin, hv⟩⟩

/-- `heap_try_erase` on a heap, for every element index: out of range and
not in the heap are reported with both arrays unchanged; otherwise the
element is erased. -/
theorem heap_try_erase_heap {slots : Array HeapSlot} {pos : Array UInt32} (i : UInt32)
    {fuel : Nat} (h : Heap slots pos) (hs : slots.size < 4294967296)
    (hp : pos.size < 4294967296) (hf : 32 ≤ fuel) :
    ∃ r slots' pos', heap_try_erase slots pos i fuel = some (r, slots', pos') ∧
      Heap slots' pos' ∧
      (pos.size ≤ i.toNat → r = .Err .OutOfBounds ∧ slots' = slots ∧ pos' = pos) ∧
      (i.toNat < pos.size → val slots pos i.toNat = none →
        r = .Err .NotLinked ∧ slots' = slots ∧ pos' = pos) ∧
      (val slots pos i.toNat ≠ none → r = .Ok i ∧ size slots' = size slots - 1 ∧
        ∀ j, val slots' pos' j = if j = i.toNat then none else val slots pos j) := by
  have hcap := h.cap
  have hs0 : slots.size.toUInt32 ≠ 0 := by
    intro c
    have := (eq_zero_iff _).mp c
    rw [size_u32 hs] at this
    omega
  have hvz : val slots pos i.toNat = none ↔ Pn pos i.toNat = 0 := by
    unfold val view
    by_cases h0 : Pn pos i.toNat = 0
    · simp [h0]
    · simp [h0]
  by_cases h0 : Pn pos i.toNat = 0
  · have hv := hvz.mpr h0
    have hz : pos.getD i.toNat 0 = 0 := (eq_zero_iff _).mpr h0
    by_cases hi : pos.size ≤ i.toNat
    · exact ⟨_, _, _, heap_try_erase_out_of_bounds hp hi fuel, h, fun _ => ⟨rfl, rfl, rfl⟩,
        fun c => by omega, fun c => absurd hv c⟩
    · exact ⟨_, _, _, heap_try_erase_not_linked hp (by omega) hs0 hz fuel, h, fun c => by omega,
        fun _ _ => ⟨rfl, rfl, rfl⟩, fun c => absurd hv c⟩
  · have hv : val slots pos i.toNat ≠ none := fun c => h0 (hvz.mp c)
    have hi' : i.toNat < pos.size := Pn_lt h0
    have hz : pos.getD i.toNat 0 ≠ 0 := fun c => h0 ((eq_zero_iff _).mp c)
    obtain ⟨s', p', e, hh, es, _, _, hvv⟩ := heap_erase_spec h h0 hf
    have c1 : ¬ ((decide (i >= (pos.size.toUInt32))) || ((slots.size.toUInt32) == (0 : UInt32)))
        = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or]
      exact ⟨by rw [pos_ge_size hp]; omega, hs0⟩
    have c2 : ¬ ((pos.getD i.toNat (0 : UInt32)) == (0 : UInt32)) = true := by
      rw [beq_iff_eq]; exact hz
    refine ⟨.Ok i, s', p', ?_, hh, fun c => by omega, fun _ c => absurd c hv,
      fun _ => ⟨rfl, es, hvv⟩⟩
    unfold heap_try_erase
    rw [if_neg c1, if_neg c2]
    simp only [e, bind, Option.bind, pure]

/-- `heap_try_update` on a heap, for every element index: out of range and
not in the heap are reported with both arrays unchanged; otherwise the
element gets the key. -/
theorem heap_try_update_heap {slots : Array HeapSlot} {pos : Array UInt32} (i : UInt32)
    (key : UInt64) {fuel : Nat} (h : Heap slots pos) (hs : slots.size < 4294967296)
    (hp : pos.size < 4294967296) (hf : 32 ≤ fuel) :
    ∃ r slots' pos', heap_try_update slots pos i key fuel = some (r, slots', pos') ∧
      Heap slots' pos' ∧
      (pos.size ≤ i.toNat → r = .Err .OutOfBounds ∧ slots' = slots ∧ pos' = pos) ∧
      (i.toNat < pos.size → val slots pos i.toNat = none →
        r = .Err .NotLinked ∧ slots' = slots ∧ pos' = pos) ∧
      (val slots pos i.toNat ≠ none → r = .Ok i ∧ size slots' = size slots ∧
        ∀ j, val slots' pos' j = if j = i.toNat then some key else val slots pos j) := by
  have hcap := h.cap
  have hs0 : slots.size.toUInt32 ≠ 0 := by
    intro c
    have := (eq_zero_iff _).mp c
    rw [size_u32 hs] at this
    omega
  have hvz : val slots pos i.toNat = none ↔ Pn pos i.toNat = 0 := by
    unfold val view
    by_cases h0 : Pn pos i.toNat = 0
    · simp [h0]
    · simp [h0]
  have c1 : pos.size ≤ i.toNat → ((decide (i >= (pos.size.toUInt32))) ||
      ((slots.size.toUInt32) == (0 : UInt32))) = true := by
    intro hi
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact Or.inl ((pos_ge_size hp i).mpr hi)
  have c1' : i.toNat < pos.size → ¬ ((decide (i >= (pos.size.toUInt32))) ||
      ((slots.size.toUInt32) == (0 : UInt32))) = true := by
    intro hi
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or]
    exact ⟨by rw [pos_ge_size hp]; omega, hs0⟩
  unfold heap_try_update
  by_cases h0 : Pn pos i.toNat = 0
  · have hv := hvz.mpr h0
    have hz : pos.getD i.toNat 0 = 0 := (eq_zero_iff _).mpr h0
    by_cases hi : pos.size ≤ i.toNat
    · rw [if_pos (c1 hi)]
      exact ⟨_, _, _, rfl, h, fun _ => ⟨rfl, rfl, rfl⟩, fun c => by omega, fun c => absurd hv c⟩
    · rw [if_neg (c1' (by omega)), if_pos (by rw [beq_iff_eq]; exact hz)]
      exact ⟨_, _, _, rfl, h, fun c => by omega, fun _ _ => ⟨rfl, rfl, rfl⟩,
        fun c => absurd hv c⟩
  · have hv : val slots pos i.toNat ≠ none := fun c => h0 (hvz.mp c)
    have hi' : i.toNat < pos.size := Pn_lt h0
    have hz : pos.getD i.toNat 0 ≠ 0 := fun c => h0 ((eq_zero_iff _).mp c)
    obtain ⟨s', p', e, hh, es, _, _, hvv⟩ := heap_update_spec (key := key) h h0 hf
    rw [if_neg (c1' hi'), if_neg (by rw [beq_iff_eq]; exact hz)]
    simp only [e, bind, Option.bind, pure]
    exact ⟨_, _, _, rfl, hh, fun c => by omega, fun _ c => absurd c hv, fun _ => ⟨rfl, es, hvv⟩⟩

/-! ## The unchecked preconditions are needed

Each statement is evaluated by the kernel on the extraction. -/

/-- A heap of elements 0 and 1 with keys 1 and 2. -/
def twoHeap : Array HeapSlot := #[⟨0, 2⟩, ⟨1, 0⟩, ⟨2, 1⟩, ⟨0, 0⟩]

/-- A heap of the element 1 with key 7; element 0 is not in it. -/
def oneHeap : Array HeapSlot := #[⟨0, 1⟩, ⟨7, 1⟩, ⟨0, 0⟩]

theorem twoHeap_valid : (heap_validate twoHeap #[1, 2] 40).map (·.1) = some true := by decide

theorem oneHeap_valid : (heap_validate oneHeap #[0, 1] 40).map (·.1) = some true := by decide

/-- `heap_decrease_key` with a larger key (5 for the top element, whose
key is 1) returns and leaves an array `heap_validate` rejects: the key
condition is needed and not checked. -/
theorem decrease_key_larger_rejected :
    ((heap_decrease_key twoHeap #[1, 2] 0 5 40).bind
      fun r => (heap_validate r.2.1 r.2.2 40).map (·.1)) = some false := by decide

/-- `heap_erase` of an element that is not in the heap does not return:
the sift-down starts at slot 0 and never leaves it. -/
theorem erase_absent_stuck : heap_erase oneHeap #[0, 1] 0 40 = none := by decide

/-- `heap_erase` of an element on an empty heap sets the size to
`2 ^ 32 - 1`. -/
theorem erase_empty_wraps :
    heap_erase #[⟨0, 0⟩, ⟨0, 0⟩] #[0, 0] 0 40
      = some ((), #[⟨0, 4294967295⟩, ⟨0, 0⟩], #[0, 0]) := by decide

/-- `heap_update` of an element that is not in the heap, to a nonzero key,
does not return. -/
theorem update_absent_stuck : heap_update oneHeap #[0, 1] 0 3 40 = none := by decide

/-- `heap_decrease_key` of an element that is not in the heap overwrites
the header slot: the size becomes the element index, here 0, and the
element that was in the heap keeps a nonzero hook. -/
theorem decrease_key_absent_rejected :
    ((heap_decrease_key oneHeap #[0, 1] 0 3 40).bind
      fun r => (heap_validate r.2.1 r.2.2 40).map (·.1)) = some false := by decide

/-- `heap_push` of an element that is in the heap already gives it two
slots. -/
theorem push_present_rejected :
    ((heap_push oneHeap #[0, 1] 1 2 40).bind
      fun r => (heap_validate r.2.1 r.2.2 40).map (·.1)) = some false := by decide

/-- `heap_build` with an item twice gives it two slots. -/
theorem build_duplicate_rejected :
    ((heap_build #[⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩] #[0, 0] #[1, 1] #[5, 3] 40).bind
      fun r => (heap_validate r.2.1 r.2.2 40).map (·.1)) = some false := by decide

end Oak.Stdlib.Intrusive.Heap
