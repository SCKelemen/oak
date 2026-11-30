import Oak.Stdlib.IntrusiveExtracted

/-!
# Oak.Stdlib.IntrusiveHeap — the extracted addressable heap refines a finite map

Universal theorems about the addressable binary min-heap of
`stdlib/intrusive_hash.oak` (`heap_*`), on the extraction, for every heap
array and hook array.

## The invariant and the abstract value

`slots[0].node` is the size `n` (`size`); the heap occupies the slots
`1..n`; `pos[i]` is the slot of element `i`, zero when `i` is not in the
heap. `Heap slots pos` says:

- `n < slots.size`;
- the slots `1..n` and the nonzero hooks are inverse to each other
  (`Links`): the hook of the element in slot `k` is `k`, and a nonzero
  hook of `i` names a slot `1..n` that holds `i`;
- no slot has a key smaller than its parent's (`Ord`, with the lower bound
  1 on the parent index).

The abstract value is `val slots pos : Nat → Option UInt64`, the key of
each element in the heap. `IntrusiveHeapValidate.lean` gives the multiset
form (`entries` up to `List.Perm`) and shows `heap_validate` decides
`Heap`.

## What is proved here

- The two sifts with a hole (`Hole`: the links and the order around a hole
  at `h` with one element in transit): `sift_up_spec` (the children of the
  hole are not below the key) and `sift_down_spec` (the parent of the hole
  is not above the key; heap order is only assumed and concluded for
  parents at or after a bound `lo`, which is what `heap_build` needs).
  The result is `Filled`: links and order restored, the element in transit
  has the key, every other element keeps its key.
- `heap_push_spec`, `heap_pop_spec`/`heap_pop_empty`, `heap_erase_spec`,
  `heap_update_spec`, `heap_decrease_key_spec`: each returns with fuel 32,
  keeps `Heap` and the array sizes, and changes `val` at the one element
  as stated. `heap_pop_spec`: the returned element has a key no key of the
  heap is below (`Heap.min`, `Heap.top_min`).
- `heap_init_spec`, `heap_hooks_init_spec`, `heap_top_spec`/`_empty`,
  `heap_key_spec`, `heap_contains_spec`, `heap_size_spec`.

## Preconditions the code does not check

`heap_push`: the element is not in the heap, its index is in range, and
`size + 1 < len(slots)`. `heap_erase`, `heap_update`, `heap_decrease_key`:
the element is in the heap. `heap_decrease_key`: the new key is not larger.
`IntrusiveHeapSafe.lean` has a kernel-evaluated witness for each, and the
safe-mode forms, which check all but the last. The bound
`slots.size ≤ 2 ^ 32` of `heap_push_spec` is the bound of a span length.
-/

namespace Oak.Stdlib.Intrusive.Heap

open Oak.Stdlib.Intrusive

/-! ## Reads -/

/-- Key of slot `k` (the default slot out of range). -/
def K (slots : Array HeapSlot) (k : Nat) : UInt64 := (slots.getD k default).key

/-- Element index of slot `k`. -/
def Nd (slots : Array HeapSlot) (k : Nat) : Nat := (slots.getD k default).node.toNat

/-- Position hook of element `i` (zero out of range). -/
def Pn (pos : Array UInt32) (i : Nat) : Nat := (pos.getD i 0).toNat

/-- Pointwise update of a function. -/
def upd {β : Type} (f : Nat → β) (a : Nat) (v : β) : Nat → β := fun j => if j = a then v else f j

@[simp] theorem upd_apply {β : Type} (f : Nat → β) (a : Nat) (v : β) (j : Nat) :
    upd f a v j = if j = a then v else f j := rfl

theorem K_set {slots : Array HeapSlot} {k : Nat} (hk : k < slots.size) (v : HeapSlot) :
    K (slots.setIfInBounds k v) = upd (K slots) k v.key := by
  funext j
  simp only [K, upd_apply, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases h : k = j
  · subst h; simp [hk]
  · have : ¬ j = k := fun e => h e.symm
    simp [h, this]

theorem Nd_set {slots : Array HeapSlot} {k : Nat} (hk : k < slots.size) (v : HeapSlot) :
    Nd (slots.setIfInBounds k v) = upd (Nd slots) k v.node.toNat := by
  funext j
  simp only [Nd, upd_apply, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases h : k = j
  · subst h; simp [hk]
  · have : ¬ j = k := fun e => h e.symm
    simp [h, this]

theorem Pn_set {pos : Array UInt32} {i : Nat} (hi : i < pos.size) (v : UInt32) :
    Pn (pos.setIfInBounds i v) = upd (Pn pos) i v.toNat := by
  funext j
  simp only [Pn, upd_apply, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases h : i = j
  · subst h; simp [hi]
  · have : ¬ j = i := fun e => h e.symm
    simp [h, this]

theorem Pn_lt {pos : Array UInt32} {i : Nat} (h : Pn pos i ≠ 0) : i < pos.size := by
  apply Classical.byContradiction
  intro hge
  apply h
  simp only [Pn, Array.getD_eq_getD_getElem?]
  rw [Array.getElem?_eq_none (by omega)]
  rfl

/-! ## Invariants over the three read functions -/

/-- The links with slot `h` a hole and element `x` in transit: every other
occupied slot names an element other than `x` whose hook points back, and
every nonzero hook other than `x`'s names an occupied slot other than the
hole that names the element. -/
structure Linked (Nd Pn : Nat → Nat) (n h x : Nat) : Prop where
  slot : ∀ k, 1 ≤ k → k ≤ n → k ≠ h → Nd k ≠ x ∧ Pn (Nd k) = k
  hook : ∀ i, i ≠ x → Pn i ≠ 0 → Pn i ≤ n ∧ Pn i ≠ h ∧ Nd (Pn i) = i

/-- The links of a heap of `n` elements: slots `1..n` and the nonzero
hooks are inverse to each other. -/
structure Links (Nd Pn : Nat → Nat) (n : Nat) : Prop where
  slot : ∀ k, 1 ≤ k → k ≤ n → Pn (Nd k) = k
  hook : ∀ i, Pn i ≠ 0 → Pn i ≤ n ∧ Nd (Pn i) = i

/-- Heap order on the slots `1..n` for every parent at or after `lo`. -/
def Ord (K : Nat → UInt64) (n lo : Nat) : Prop :=
  ∀ k, k ≤ n → lo ≤ k / 2 → (K (k / 2)).toNat ≤ (K k).toNat

/-- Heap order around a hole at `h`: every pair not touching the hole is in
order, and the children of the hole are not below its parent. -/
structure HoleOrd (K : Nat → UInt64) (n lo h : Nat) : Prop where
  ord : ∀ k, k ≤ n → lo ≤ k / 2 → k ≠ h → k / 2 ≠ h → (K (k / 2)).toNat ≤ (K k).toNat
  skip : ∀ k, k ≤ n → k / 2 = h → lo ≤ h / 2 → (K (h / 2)).toNat ≤ (K k).toNat

/-- The abstract value: the key of element `i`, `none` when it is not in
the heap. -/
def view (K : Nat → UInt64) (Pn : Nat → Nat) (i : Nat) : Option UInt64 :=
  if Pn i = 0 then none else some (K (Pn i))

/-- Filling the hole with `x`. -/
theorem Linked.fill {Nd Pn : Nat → Nat} {n h x : Nat} (lk : Linked Nd Pn n h x)
    (h1 : 1 ≤ h) (hn : h ≤ n) : Links (upd Nd h x) (upd Pn x h) n := by
  constructor
  · intro k k1 kn
    by_cases hk : k = h
    · subst hk; simp
    · have := lk.slot k k1 kn hk
      simp [hk, this.1, this.2]
  · intro i hi
    by_cases hx : i = x
    · subst hx; simp; omega
    · simp only [upd_apply, hx, ↓reduceIte] at hi ⊢
      have := lk.hook i hx hi
      simp [this.2.1, this.2.2, this.1]

theorem HoleOrd.fill {K : Nat → UInt64} {n lo h : Nat} (ho : HoleOrd K n lo h) (key : UInt64)
    (h1 : 1 ≤ h) (up : lo ≤ h / 2 → (K (h / 2)).toNat ≤ key.toNat)
    (dn : ∀ k, k ≤ n → k / 2 = h → key.toNat ≤ (K k).toNat) : Ord (upd K h key) n lo := by
  intro k kn klo
  have hne : h / 2 ≠ h := by omega
  by_cases hk : k = h
  · subst hk
    simp only [upd_apply, hne, ↓reduceIte]
    exact up klo
  · by_cases hp : k / 2 = h
    · simp only [upd_apply, hk, hp, ↓reduceIte]
      exact dn k kn hp
    · simp only [upd_apply, hk, hp, ↓reduceIte]
      exact ho.ord k kn klo hk hp

theorem view_fill_other {K : Nat → UInt64} {Nd Pn : Nat → Nat} {n h x : Nat}
    (lk : Linked Nd Pn n h x) (key : UInt64) (i : Nat) (hi : i ≠ x) :
    view (upd K h key) (upd Pn x h) i = view K Pn i := by
  simp only [view, upd_apply, hi, ↓reduceIte]
  by_cases h0 : Pn i = 0
  · simp [h0]
  · simp [h0, (lk.hook i hi h0).2.1]

theorem view_fill_self (K : Nat → UInt64) (Pn : Nat → Nat) {h : Nat} (x : Nat) (key : UInt64)
    (h1 : 1 ≤ h) : view (upd K h key) (upd Pn x h) x = some key := by
  have : h ≠ 0 := by omega
  simp [view, this]

/-- Moving slot `p` into the hole `h` (either direction): the links. -/
theorem Linked.move {Nd Pn : Nat → Nat} {n h x p : Nat} (lk : Linked Nd Pn n h x)
    (h1 : 1 ≤ h) (hn : h ≤ n) (p1 : 1 ≤ p) (pn : p ≤ n) (hp : p ≠ h) :
    Linked (upd Nd h (Nd p)) (upd Pn (Nd p) h) n p x := by
  have sp := lk.slot p p1 pn hp
  constructor
  · intro k k1 kn kp
    by_cases hk : k = h
    · subst hk; simp [sp.1]
    · have sk := lk.slot k k1 kn hk
      have : Nd k ≠ Nd p := by
        intro e; rw [e] at sk; omega
      simp [hk, sk.1, sk.2, this]
  · intro i hi h0
    by_cases hip : i = Nd p
    · subst hip; simp; omega
    · simp only [upd_apply, hip, ↓reduceIte] at h0 ⊢
      have hk := lk.hook i hi h0
      have : Pn i ≠ p := by
        intro e; rw [e] at hk; omega
      simp [hk.1, hk.2.1, hk.2.2, this]

theorem view_move {K : Nat → UInt64} {Nd Pn : Nat → Nat} {n h x p : Nat}
    (lk : Linked Nd Pn n h x) (h1 : 1 ≤ h) (p1 : 1 ≤ p) (pn : p ≤ n) (hp : p ≠ h)
    (i : Nat) (hi : i ≠ x) :
    view (upd K h (K p)) (upd Pn (Nd p) h) i = view K Pn i := by
  have sp := lk.slot p p1 pn hp
  by_cases hip : i = Nd p
  · subst hip
    have : h ≠ 0 := by omega
    have : p ≠ 0 := by omega
    simp [view, sp.2, *]
  · simp only [view, upd_apply, hip, ↓reduceIte]
    by_cases h0 : Pn i = 0
    · simp [h0]
    · simp [h0, (lk.hook i hi h0).2.1]

/-- A sift-up step: the parent moves down into the hole. -/
theorem HoleOrd.up {K : Nat → UInt64} {n h : Nat} (ho : HoleOrd K n 1 h) {key : UInt64}
    (hp : h / 2 ≠ 0) (hlt : key.toNat < (K (h / 2)).toNat)
    (dn : ∀ k, k ≤ n → k / 2 = h → key.toNat ≤ (K k).toNat) (hn : h ≤ n) :
    HoleOrd (upd K h (K (h / 2))) n 1 (h / 2) ∧
      ∀ k, k ≤ n → k / 2 = h / 2 → key.toNat ≤ (upd K h (K (h / 2)) k).toNat := by
  have hne : h / 2 ≠ h := by omega
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro k kn klo kh kp
    by_cases hk : k = h
    · subst hk; exact absurd rfl kp
    · by_cases hkp : k / 2 = h
      · simp only [upd_apply, hk, hkp, ↓reduceIte]
        exact ho.skip k kn hkp (by omega)
      · simp only [upd_apply, hk, hkp, ↓reduceIte]
        exact ho.ord k kn klo hk hkp
  · intro k kn kp plo
    have hpp : h / 2 / 2 ≠ h := by omega
    have o1 := ho.ord (h / 2) (by omega) plo hne hpp
    by_cases hk : k = h
    · subst hk; simp only [upd_apply, hpp, ↓reduceIte]; exact o1
    · simp only [upd_apply, hk, hpp, ↓reduceIte]
      have := ho.ord k kn (by omega) hk (by omega)
      rw [kp] at this
      omega
  · intro k kn kp
    by_cases hk : k = h
    · subst hk; simp only [upd_apply, ↓reduceIte]; omega
    · simp only [upd_apply, hk, ↓reduceIte]
      have := ho.ord k kn (by omega) hk (by omega)
      rw [kp] at this
      omega

/-- A sift-down step: the smaller child `c` moves up into the hole. -/
theorem HoleOrd.down {K : Nat → UInt64} {n lo h c : Nat} (ho : HoleOrd K n lo h) {key : UInt64}
    (hlo : lo ≤ h) (h1 : 1 ≤ h) (cn : c ≤ n) (hc : c / 2 = h)
    (hmin : ∀ k, k ≤ n → k / 2 = h → (K c).toNat ≤ (K k).toNat)
    (hlt : (K c).toNat < key.toNat) :
    HoleOrd (upd K h (K c)) n lo c ∧
      (lo ≤ c / 2 → (upd K h (K c) (c / 2)).toNat ≤ key.toNat) := by
  have hch : c ≠ h := by omega
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro k kn klo kc kpc
    by_cases hk : k = h
    · subst hk
      have : k / 2 ≠ k := by omega
      simp only [upd_apply, this, ↓reduceIte]
      exact ho.skip c cn hc klo
    · by_cases hkp : k / 2 = h
      · simp only [upd_apply, hk, hkp, ↓reduceIte]
        exact hmin k kn hkp
      · simp only [upd_apply, hk, hkp, ↓reduceIte]
        exact ho.ord k kn klo hk hkp
  · intro k kn kp _
    have hk : k ≠ h := by omega
    simp only [upd_apply, hk, hc, ↓reduceIte]
    have := ho.ord k kn (by omega) hk (by omega)
    rw [kp] at this
    exact this
  · intro _
    simp only [upd_apply, hc, ↓reduceIte]
    omega

/-! ## Machine arithmetic -/

theorem shr1 (a : UInt32) : (a >>> (1 : UInt32)).toNat = a.toNat / 2 := by
  rw [UInt32.toNat_shiftRight]
  simp [Nat.shiftRight_eq_div_pow]

theorem shl1 (a : UInt32) (h : a.toNat * 2 < 4294967296) :
    (a <<< (1 : UInt32)).toNat = a.toNat * 2 := by
  rw [UInt32.toNat_shiftLeft]
  simp [Nat.shiftLeft_eq]
  omega

theorem add1 (a : UInt32) (h : a.toNat + 1 < 4294967296) : (a + 1).toNat = a.toNat + 1 := by
  rw [UInt32.toNat_add]
  simp; omega

theorem sub1 (a : UInt32) (h : 1 ≤ a.toNat) : (a - 1).toNat = a.toNat - 1 := by
  rw [UInt32.toNat_sub_of_le]
  · rfl
  · rw [UInt32.le_iff_toNat_le]; exact h

theorem eq_zero_iff (a : UInt32) : a = 0 ↔ a.toNat = 0 := by
  rw [← UInt32.toNat_inj]; rfl

/-! ## The sifts -/

/-- What a sift keeps: the array sizes, the header slot's size field, and
the key of every element other than the one in transit. -/
structure Same (slots : Array HeapSlot) (pos : Array UInt32) (slots' : Array HeapSlot)
    (pos' : Array UInt32) (x : Nat) : Prop where
  ssz : slots'.size = slots.size
  psz : pos'.size = pos.size
  zero : Nd slots' 0 = Nd slots 0
  view : ∀ i, i ≠ x → view (K slots') (Pn pos') i = view (K slots) (Pn pos) i

theorem Same.refl (slots : Array HeapSlot) (pos : Array UInt32) (x : Nat) :
    Same slots pos slots pos x := ⟨rfl, rfl, rfl, fun _ _ => rfl⟩

theorem Same.trans {s1 s2 s3 : Array HeapSlot} {p1 p2 p3 : Array UInt32} {x : Nat}
    (a : Same s1 p1 s2 p2 x) (b : Same s2 p2 s3 p3 x) : Same s1 p1 s3 p3 x :=
  ⟨b.ssz.trans a.ssz, b.psz.trans a.psz, b.zero.trans a.zero,
    fun i hi => (b.view i hi).trans (a.view i hi)⟩

/-- The state of a sift: a hole at `h`, element `x` in transit. -/
structure Hole (slots : Array HeapSlot) (pos : Array UInt32) (n lo h x : Nat) : Prop where
  lk : Linked (Nd slots) (Pn pos) n h x
  ho : HoleOrd (K slots) n lo h
  h1 : 1 ≤ h
  hn : h ≤ n
  hlo : lo ≤ h
  cap : n < slots.size

/-- Moving slot `c` into the hole, on the arrays. -/
theorem Hole.move {slots : Array HeapSlot} {pos : Array UInt32} {n lo h x c : Nat}
    (inv : Hole slots pos n lo h x) (hole : UInt32) (hh : hole.toNat = h)
    (c1 : 1 ≤ c) (cn : c ≤ n) (hc : c ≠ h) :
    Linked (Nd (slots.setIfInBounds h (slots.getD c default)))
        (Pn (pos.setIfInBounds (Nd slots c) hole)) n c x ∧
      K (slots.setIfInBounds h (slots.getD c default)) = upd (K slots) h (K slots c) ∧
      Same slots pos (slots.setIfInBounds h (slots.getD c default))
        (pos.setIfInBounds (Nd slots c) hole) x := by
  have hsz : h < slots.size := by have := inv.cap; have := inv.hn; omega
  have sc := inv.lk.slot c c1 cn hc
  have hps : Nd slots c < pos.size := Pn_lt (by rw [sc.2]; omega)
  have eK : K (slots.setIfInBounds h (slots.getD c default)) = upd (K slots) h (K slots c) :=
    K_set hsz _
  have eN : Nd (slots.setIfInBounds h (slots.getD c default)) = upd (Nd slots) h (Nd slots c) :=
    Nd_set hsz _
  have eP : Pn (pos.setIfInBounds (Nd slots c) hole) = upd (Pn pos) (Nd slots c) h := by
    rw [Pn_set hps, hh]
  refine ⟨?_, eK, ?_⟩
  · rw [eN, eP]
    exact inv.lk.move inv.h1 inv.hn c1 cn hc
  · refine ⟨by simp, by simp, ?_, ?_⟩
    · rw [eN]
      have : (0 : Nat) ≠ h := by have := inv.h1; omega
      simp [this]
    · intro i hi
      rw [eK, eP]
      exact view_move inv.lk inv.h1 c1 cn hc i hi

theorem up_eq (slots : Array HeapSlot) (pos : Array UInt32) (key : UInt64) (hole parent : UInt32)
    (fuel : Nat) :
    heap_sift_up.loop1 slots pos key hole parent (fuel + 1) =
      if parent.toNat ≠ 0 ∧ key.toNat < (K slots parent.toNat).toNat then
        heap_sift_up.loop1 (slots.setIfInBounds hole.toNat (slots.getD parent.toNat default))
          (pos.setIfInBounds (Nd slots parent.toNat) hole) key parent (parent >>> (1 : UInt32)) fuel
      else some (slots, pos, hole, parent) := by
  rw [heap_sift_up.loop1]
  have hc : ((parent != 0 && decide (key < (slots.getD parent.toNat default).key)) = true) ↔
      (parent.toNat ≠ 0 ∧ key.toNat < (K slots parent.toNat).toNat) := by
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, eq_zero_iff,
      UInt64.lt_iff_toNat_lt, K]
  by_cases h : parent.toNat ≠ 0 ∧ key.toNat < (K slots parent.toNat).toNat
  · rw [if_pos h, if_pos (hc.mpr h)]; rfl
  · rw [if_neg h, if_neg (fun c => h (hc.mp c))]; rfl

theorem up_loop {n x : Nat} {key : UInt64} : ∀ (fuel : Nat) (slots : Array HeapSlot)
    (pos : Array UInt32) (hole : UInt32),
    Hole slots pos n 1 hole.toNat x →
    (∀ k, k ≤ n → k / 2 = hole.toNat → key.toNat ≤ (K slots k).toNat) →
    hole.toNat < 2 ^ fuel →
    ∃ slots' pos' hole' par',
      heap_sift_up.loop1 slots pos key hole (hole >>> (1 : UInt32)) fuel
        = some (slots', pos', hole', par') ∧
      Hole slots' pos' n 1 hole'.toNat x ∧
      (∀ k, k ≤ n → k / 2 = hole'.toNat → key.toNat ≤ (K slots' k).toNat) ∧
      (1 ≤ hole'.toNat / 2 → (K slots' (hole'.toNat / 2)).toNat ≤ key.toNat) ∧
      Same slots pos slots' pos' x := by
  intro fuel
  induction fuel with
  | zero =>
    intro slots pos hole inv _ hf
    have := inv.h1
    simp at hf
    omega
  | succ fuel ih =>
    intro slots pos hole inv dn hf
    rw [up_eq, shr1]
    by_cases hc : hole.toNat / 2 ≠ 0 ∧ key.toNat < (K slots (hole.toNat / 2)).toNat
    · rw [if_pos hc]
      have hne : hole.toNat / 2 ≠ hole.toNat := by have := inv.h1; omega
      have hpn : hole.toNat / 2 ≤ n := by have := inv.hn; omega
      obtain ⟨lk', eK, same⟩ := inv.move hole rfl (by omega) hpn hne
      obtain ⟨ho', dn'⟩ := inv.ho.up hc.1 hc.2 dn inv.hn
      have inv' : Hole (slots.setIfInBounds hole.toNat (slots.getD (hole.toNat / 2) default))
          (pos.setIfInBounds (Nd slots (hole.toNat / 2)) hole) n 1
          (hole >>> (1 : UInt32)).toNat x := by
        rw [shr1]
        exact ⟨lk', by rw [eK]; exact ho', by omega, hpn, by omega, by simpa using inv.cap⟩
      have hf' : (hole >>> (1 : UInt32)).toNat < 2 ^ fuel := by
        rw [shr1]; rw [Nat.pow_succ] at hf; omega
      obtain ⟨s', p', h', q', e, i', d', u', sm⟩ := ih _ _ _ inv'
        (by rw [shr1, eK]; exact dn') hf'
      exact ⟨s', p', h', q', e, i', d', u', same.trans sm⟩
    · rw [if_neg hc]
      refine ⟨slots, pos, hole, _, rfl, inv, dn, ?_, Same.refl _ _ _⟩
      intro h1
      have : hole.toNat / 2 ≠ 0 := by omega
      have := fun h => hc ⟨this, h⟩
      omega

/-- What a sift establishes once the element in transit is stored. -/
structure Filled (slots : Array HeapSlot) (pos : Array UInt32) (slots' : Array HeapSlot)
    (pos' : Array UInt32) (n lo x : Nat) (key : UInt64) : Prop where
  links : Links (Nd slots') (Pn pos') n
  ord : Ord (K slots') n lo
  same : Same slots pos slots' pos' x
  self : view (K slots') (Pn pos') x = some key

/-- Storing the element in transit into the hole. -/
theorem Hole.fill {slots : Array HeapSlot} {pos : Array UInt32} {n lo : Nat} {x hole : UInt32}
    (inv : Hole slots pos n lo hole.toNat x.toNat) {x' : UInt32} (hx' : x'.toNat = x.toNat)
    (hx : x.toNat < pos.size) (key : UInt64)
    (up : lo ≤ hole.toNat / 2 → (K slots (hole.toNat / 2)).toNat ≤ key.toNat)
    (dn : ∀ k, k ≤ n → k / 2 = hole.toNat → key.toNat ≤ (K slots k).toNat) :
    Filled slots pos (slots.setIfInBounds hole.toNat ({ key := key, node := x' } : HeapSlot))
      (pos.setIfInBounds x'.toNat hole) n lo x.toNat key := by
  have hsz : hole.toNat < slots.size := by have := inv.cap; have := inv.hn; omega
  rw [hx']
  have eK := K_set hsz ({ key := key, node := x' } : HeapSlot)
  have eN := Nd_set hsz ({ key := key, node := x' } : HeapSlot)
  have eP := Pn_set hx hole
  simp only [hx'] at eN
  refine ⟨?_, ?_, ⟨by simp, by simp, ?_, ?_⟩, ?_⟩
  · rw [eN, eP]; exact inv.lk.fill inv.h1 inv.hn
  · rw [eK]; exact inv.ho.fill key inv.h1 up dn
  · rw [eN]
    have : (0 : Nat) ≠ hole.toNat := by have := inv.h1; omega
    simp [this]
  · intro i hi
    rw [eK, eP]; exact view_fill_other inv.lk key i hi
  · rw [eK, eP]; exact view_fill_self _ _ _ key inv.h1

/-- `heap_sift_up` at a hole whose children are not below `key`. -/
theorem sift_up_spec {slots : Array HeapSlot} {pos : Array UInt32} {n : Nat} {start x : UInt32}
    {key : UInt64} {fuel : Nat} (inv : Hole slots pos n 1 start.toNat x.toNat)
    (dn : ∀ k, k ≤ n → k / 2 = start.toNat → key.toNat ≤ (K slots k).toNat)
    (hx : x.toNat < pos.size) (hf : start.toNat < 2 ^ fuel) :
    ∃ slots' pos', heap_sift_up slots pos start key x fuel = some ((), slots', pos') ∧
      Filled slots pos slots' pos' n 1 x.toNat key := by
  obtain ⟨s', p', h', q', e, inv', dn', up', sm⟩ := up_loop (key := key) fuel slots pos start inv dn hf
  unfold heap_sift_up
  simp only [e, bind, Option.bind, pure]
  refine ⟨_, _, rfl, ?_⟩
  have f := inv'.fill rfl (by rw [sm.psz]; exact hx) key up' dn'
  exact ⟨f.links, f.ord, sm.trans f.same, f.self⟩

/-- The child the sift-down loop compares against: the smaller one. -/
def pick (slots : Array HeapSlot) (n hole : UInt32) : UInt32 :=
  if ((decide ((hole <<< (1 : UInt32)) < n)) && (decide ((slots.getD ((hole <<< (1 : UInt32)) + (1 : UInt32)).toNat (default : HeapSlot)).key < (slots.getD (hole <<< (1 : UInt32)).toNat (default : HeapSlot)).key))) then
    (hole <<< (1 : UInt32)) + (1 : UInt32)
  else hole <<< (1 : UInt32)

theorem down_eq (slots : Array HeapSlot) (pos : Array UInt32) (key : UInt64) (n half hole : UInt32)
    (going : Bool) (fuel : Nat) :
    heap_sift_down.loop1 slots pos key n half hole going (fuel + 1) =
      if (going && (decide (hole <= half))) then
        if (slots.getD (pick slots n hole).toNat default).key < key then
          heap_sift_down.loop1
            (slots.setIfInBounds hole.toNat (slots.getD (pick slots n hole).toNat default))
            (pos.setIfInBounds (Nd slots (pick slots n hole).toNat) hole) key n half
            (pick slots n hole) going fuel
        else heap_sift_down.loop1 slots pos key n half hole false fuel
      else some (slots, pos, hole, going) := by
  rw [heap_sift_down.loop1]
  by_cases h : (going && (decide (hole <= half))) = true
  · rw [if_pos h, if_pos h]
    unfold pick
    dsimp only
    by_cases hp : ((decide ((hole <<< (1 : UInt32)) < n)) && (decide ((slots.getD ((hole <<< (1 : UInt32)) + (1 : UInt32)).toNat (default : HeapSlot)).key < (slots.getD (hole <<< (1 : UInt32)).toNat (default : HeapSlot)).key))) = true
    · rw [if_pos hp, if_pos hp]
      simp only [bind, Option.bind, pure]
      by_cases hm : (slots.getD ((hole <<< (1 : UInt32)) + (1 : UInt32)).toNat (default : HeapSlot)).key < key
      · rw [if_pos hm, if_pos (decide_eq_true hm)]; rfl
      · rw [if_neg hm, if_neg (fun c => hm (of_decide_eq_true c))]
    · rw [if_neg hp, if_neg hp]
      simp only [bind, Option.bind, pure]
      by_cases hm : (slots.getD (hole <<< (1 : UInt32)).toNat (default : HeapSlot)).key < key
      · rw [if_pos hm, if_pos (decide_eq_true hm)]; rfl
      · rw [if_neg hm, if_neg (fun c => hm (of_decide_eq_true c))]
  · rw [if_neg h, if_neg h]; rfl

theorem pick_spec (slots : Array HeapSlot) {n hole : UInt32}
    (hh : hole.toNat ≤ n.toNat / 2) :
    (pick slots n hole).toNat / 2 = hole.toNat ∧ (pick slots n hole).toNat ≤ n.toNat ∧
      hole.toNat * 2 ≤ (pick slots n hole).toNat ∧
      ∀ k, k ≤ n.toNat → k / 2 = hole.toNat →
        (K slots (pick slots n hole).toNat).toNat ≤ (K slots k).toNat := by
  have hlt := n.toNat_lt
  have e : (hole <<< (1 : UInt32)).toNat = hole.toNat * 2 := shl1 _ (by omega)
  unfold pick
  by_cases hp : ((decide ((hole <<< (1 : UInt32)) < n)) && (decide ((slots.getD ((hole <<< (1 : UInt32)) + (1 : UInt32)).toNat (default : HeapSlot)).key < (slots.getD (hole <<< (1 : UInt32)).toNat (default : HeapSlot)).key))) = true
  · rw [if_pos hp]
    simp only [Bool.and_eq_true, decide_eq_true_eq, UInt32.lt_iff_toNat_lt,
      UInt64.lt_iff_toNat_lt] at hp
    have e2 : ((hole <<< (1 : UInt32)) + (1 : UInt32)).toNat = hole.toNat * 2 + 1 := by
      rw [add1 _ (by omega), e]
    rw [e2, e] at hp
    rw [e2]
    refine ⟨by omega, by omega, by omega, ?_⟩
    intro k kn kh
    have hk : k = hole.toNat * 2 ∨ k = hole.toNat * 2 + 1 := by omega
    have h2 := hp.2
    rcases hk with hk | hk
    · rw [hk]; simp only [K]; omega
    · rw [hk]; omega
  · rw [if_neg hp]
    simp only [Bool.and_eq_true, decide_eq_true_eq, UInt32.lt_iff_toNat_lt,
      UInt64.lt_iff_toNat_lt, not_and, Nat.not_lt] at hp
    rw [e] at hp ⊢
    refine ⟨by omega, by omega, by omega, ?_⟩
    intro k kn kh
    have hk : k = hole.toNat * 2 ∨ k = hole.toNat * 2 + 1 := by omega
    rcases hk with hk | hk
    · rw [hk]; omega
    · have e2 : ((hole <<< (1 : UInt32)) + (1 : UInt32)).toNat = hole.toNat * 2 + 1 := by
        rw [add1 _ (by omega), e]
      have h2 := hp (by omega)
      rw [e2] at h2
      rw [hk]; simp only [K]; exact h2

theorem down_loop {N lo x : Nat} {key : UInt64} {n half : UInt32} (hn : n.toNat = N)
    (hhalf : half.toNat = N / 2) : ∀ (fuel : Nat) (slots : Array HeapSlot) (pos : Array UInt32)
    (hole : UInt32) (going : Bool),
    Hole slots pos N lo hole.toNat x →
    (lo ≤ hole.toNat / 2 → (K slots (hole.toNat / 2)).toNat ≤ key.toNat) →
    (going = false → ∀ k, k ≤ N → k / 2 = hole.toNat → key.toNat ≤ (K slots k).toNat) →
    (going = true → N < hole.toNat * 2 ^ fuel) → 1 ≤ fuel →
    ∃ slots' pos' hole' going',
      heap_sift_down.loop1 slots pos key n half hole going fuel
        = some (slots', pos', hole', going') ∧
      Hole slots' pos' N lo hole'.toNat x ∧
      (lo ≤ hole'.toNat / 2 → (K slots' (hole'.toNat / 2)).toNat ≤ key.toNat) ∧
      (∀ k, k ≤ N → k / 2 = hole'.toNat → key.toNat ≤ (K slots' k).toNat) ∧
      Same slots pos slots' pos' x := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ h; omega
  | succ fuel ih =>
    intro slots pos hole going inv up dn hf _
    rw [down_eq]
    by_cases hg : (going && (decide (hole <= half))) = true
    · rw [if_pos hg]
      simp only [Bool.and_eq_true, decide_eq_true_eq, UInt32.le_iff_toNat_le] at hg
      obtain ⟨hgo, hle⟩ := hg
      rw [hhalf] at hle
      have h1 := inv.h1
      obtain ⟨c2, cn, cge, cmin⟩ := pick_spec slots (n := n) (hole := hole) (by rw [hn]; exact hle)
      rw [hn] at cn cmin
      have hfu := hf hgo
      have hfuel : 1 ≤ fuel := by
        cases fuel with
        | zero => simp at hfu; omega
        | succ f => omega
      by_cases hm : (slots.getD (pick slots n hole).toNat default).key < key
      · rw [if_pos hm]
        have hm' : (K slots (pick slots n hole).toNat).toNat < key.toNat :=
          UInt64.lt_iff_toNat_lt.mp hm
        obtain ⟨lk', eK, same⟩ := inv.move hole rfl (c := (pick slots n hole).toNat)
          (by omega) cn (by omega)
        obtain ⟨ho', up'⟩ := inv.ho.down inv.hlo h1 cn c2 cmin hm'
        have inv' : Hole (slots.setIfInBounds hole.toNat
            (slots.getD (pick slots n hole).toNat default))
            (pos.setIfInBounds (Nd slots (pick slots n hole).toNat) hole) N lo
            (pick slots n hole).toNat x :=
          ⟨lk', by rw [eK]; exact ho', by omega, cn, by have := inv.hlo; omega,
            by simpa using inv.cap⟩
        have hf' : going = true → N < (pick slots n hole).toNat * 2 ^ fuel := by
          intro _
          rw [Nat.pow_succ] at hfu
          have : hole.toNat * 2 * 2 ^ fuel ≤ (pick slots n hole).toNat * 2 ^ fuel :=
            Nat.mul_le_mul_right _ cge
          have e : hole.toNat * (2 ^ fuel * 2) = hole.toNat * 2 * 2 ^ fuel := by
            rw [Nat.mul_comm (2 ^ fuel) 2, Nat.mul_assoc]
          omega
        obtain ⟨s', p', h', g', e, i', u', d', sm⟩ := ih _ _ _ going inv'
          (by rw [eK]; exact up') (by intro hgf; rw [hgo] at hgf; cases hgf) hf' hfuel
        exact ⟨s', p', h', g', e, i', u', d', same.trans sm⟩
      · rw [if_neg hm]
        have hm' : key.toNat ≤ (K slots (pick slots n hole).toNat).toNat := by
          have : ¬ (K slots (pick slots n hole).toNat).toNat < key.toNat :=
            fun h => hm (UInt64.lt_iff_toNat_lt.mpr h)
          omega
        exact ih slots pos hole false inv up
          (fun _ k kn kh => Nat.le_trans hm' (cmin k kn kh)) (by intro h; cases h) hfuel
    · rw [if_neg hg]
      refine ⟨slots, pos, hole, going, rfl, inv, up, ?_, Same.refl _ _ _⟩
      cases going with
      | false => exact dn rfl
      | true =>
        simp only [Bool.true_and, decide_eq_true_eq, UInt32.le_iff_toNat_le] at hg
        rw [hhalf] at hg
        intro k kn kh
        omega

/-- `heap_sift_down` at a hole whose parent is not above `key`. -/
theorem sift_down_spec {slots : Array HeapSlot} {pos : Array UInt32} {N lo : Nat}
    {start x : UInt32} {key : UInt64} {fuel : Nat} (inv : Hole slots pos N lo start.toNat x.toNat)
    (hN : Nd slots 0 = N)
    (up : lo ≤ start.toNat / 2 → (K slots (start.toNat / 2)).toNat ≤ key.toNat)
    (hx : x.toNat < pos.size) (hf : N < start.toNat * 2 ^ fuel) :
    ∃ slots' pos', heap_sift_down slots pos start key x fuel = some ((), slots', pos') ∧
      Filled slots pos slots' pos' N lo x.toNat key := by
  have hfuel : 1 ≤ fuel := by
    cases fuel with
    | zero => have := inv.hn; simp at hf; omega
    | succ f => omega
  obtain ⟨s', p', h', g', e, inv', up', dn', sm⟩ :=
    down_loop (key := key) (n := (slots.getD 0 default).node)
      (half := (slots.getD 0 default).node >>> (1 : UInt32)) hN (by rw [shr1]; rw [← hN]; rfl)
      fuel slots pos start true inv up (by intro h; cases h) (fun _ => hf) hfuel
  unfold heap_sift_down
  simp only [e, bind, Option.bind, pure]
  refine ⟨_, _, rfl, ?_⟩
  have f := inv'.fill rfl (by rw [sm.psz]; exact hx) key up' dn'
  exact ⟨f.links, f.ord, sm.trans f.same, f.self⟩

/-! ## The heap invariant and the abstract value -/

/-- Number of elements: the size field of the header slot. -/
def size (slots : Array HeapSlot) : Nat := Nd slots 0

/-- The invariant of the addressable heap: the size is below the length of
the heap array, the slots `1..size` and the nonzero hooks are inverse to
each other, and no slot has a key smaller than its parent's. -/
structure Heap (slots : Array HeapSlot) (pos : Array UInt32) : Prop where
  cap : size slots < slots.size
  links : Links (Nd slots) (Pn pos) (size slots)
  ord : Ord (K slots) (size slots) 1

/-- The abstract value: the key of element `i`, `none` when `i` is not in
the heap. -/
def val (slots : Array HeapSlot) (pos : Array UInt32) (i : Nat) : Option UInt64 :=
  view (K slots) (Pn pos) i

theorem K_hdr {slots : Array HeapSlot} (h0 : 0 < slots.size) (m : UInt32) :
    K (slots.setIfInBounds 0 { (slots.getD 0 (default : HeapSlot)) with node := m }) = K slots := by
  rw [K_set h0]
  funext j
  by_cases hj : j = 0
  · subst hj; simp only [upd_apply, ↓reduceIte]; rfl
  · simp only [upd_apply, hj, ↓reduceIte]

theorem Nd_hdr {slots : Array HeapSlot} (h0 : 0 < slots.size) (m : UInt32) :
    Nd (slots.setIfInBounds 0 { (slots.getD 0 (default : HeapSlot)) with node := m })
      = upd (Nd slots) 0 m.toNat := Nd_set h0 _

/-- The top slot has a least key. -/
theorem Heap.min {slots : Array HeapSlot} {pos : Array UInt32} (h : Heap slots pos) :
    ∀ k, 1 ≤ k → k ≤ size slots → (K slots 1).toNat ≤ (K slots k).toNat := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro k1 kn
    by_cases hk : k = 1
    · subst hk; exact Nat.le_refl _
    · have h1 := h.ord k kn (by omega)
      have h2 := ih (k / 2) (by omega) (by omega) (by omega)
      omega

/-- After the size is raised by one, the new last slot is a hole for an
element that is not in the heap. -/
theorem Heap.push_ready {slots : Array HeapSlot} {pos : Array UInt32} (h : Heap slots pos)
    {i : Nat} (hout : Pn pos i = 0) (m : UInt32)
    (hroom : size slots + 1 < slots.size) :
    Hole (slots.setIfInBounds 0 { (slots.getD 0 (default : HeapSlot)) with node := m }) pos
      (size slots + 1) 1 (size slots + 1) i := by
  have h0 : 0 < slots.size := by omega
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, by omega, by omega, by omega, by simp; omega⟩
  · intro k k1 kn kh
    rw [Nd_hdr h0]
    have hk0 : k ≠ 0 := by omega
    simp only [upd_apply, hk0, ↓reduceIte]
    have := h.links.slot k k1 (by omega)
    refine ⟨?_, this⟩
    intro e; rw [e] at this; omega
  · intro j _ hp
    rw [Nd_hdr h0]
    have := h.links.hook j hp
    simp only [upd_apply, hp, ↓reduceIte]
    exact ⟨by omega, by omega, this.2⟩
  · intro k kn klo kh _
    rw [K_hdr h0]
    exact h.ord k (by omega) klo
  · intro k kn kp _
    omega

/-- After the size is lowered by one and the hook of an element is
cleared: the abstract value loses that element; if it was in the last slot
the heap is whole, otherwise its slot is a hole for the last element. -/
theorem Heap.unlink {slots : Array HeapSlot} {pos : Array UInt32} (h : Heap slots pos)
    {i : Nat} (hin : Pn pos i ≠ 0) (m : UInt32) (hm : m.toNat = size slots - 1) :
    (∀ j, view (K (slots.setIfInBounds 0 { (slots.getD 0 (default : HeapSlot)) with node := m }))
        (Pn (pos.setIfInBounds i 0)) j = if j = i then none else val slots pos j) ∧
    (Pn pos i = size slots →
      Heap (slots.setIfInBounds 0 { (slots.getD 0 (default : HeapSlot)) with node := m })
        (pos.setIfInBounds i 0)) ∧
    (Pn pos i ≠ size slots →
      Hole (slots.setIfInBounds 0 { (slots.getD 0 (default : HeapSlot)) with node := m })
        (pos.setIfInBounds i 0) (size slots - 1) 1 (Pn pos i) (Nd slots (size slots)) ∧
      Nd slots (size slots) ≠ i ∧ Nd slots (size slots) < pos.size) := by
  have h0 : 0 < slots.size := by have := h.cap; omega
  have hi : i < pos.size := Pn_lt hin
  have hk := h.links.hook i hin
  have eK := K_hdr h0 m
  have eN := Nd_hdr h0 m
  have eP := Pn_set hi (0 : UInt32)
  have z : (0 : UInt32).toNat = 0 := rfl
  rw [z] at eP
  have es : size (slots.setIfInBounds 0
      { (slots.getD 0 (default : HeapSlot)) with node := m }) = size slots - 1 := by
    unfold size; rw [eN]; simp [hm]; rfl
  have esz : (slots.setIfInBounds 0
      { (slots.getD 0 (default : HeapSlot)) with node := m }).size = slots.size := by simp
  have hcap := h.cap
  refine ⟨?_, ?_, ?_⟩
  · intro j
    rw [eK, eP]
    by_cases hj : j = i
    · subst hj; simp [view]
    · simp [view, val, hj]
  · intro hp
    refine ⟨by rw [es, esz]; omega, ?_, ?_⟩
    · rw [es, eN, eP]
      constructor
      · intro k k1 kn
        have hk0 : k ≠ 0 := by omega
        have sk := h.links.slot k k1 (by omega)
        have : Nd slots k ≠ i := by
          intro e; rw [e] at sk; omega
        simp [hk0, this, sk]
      · intro j hj
        by_cases hji : j = i
        · subst hji; simp at hj
        · simp only [upd_apply, hji, ↓reduceIte] at hj ⊢
          have hkj := h.links.hook j hj
          have : Pn pos j ≠ size slots := by
            intro e; rw [e] at hkj; rw [hp] at hk; omega
          simp only [hj, ↓reduceIte]
          exact ⟨by omega, hkj.2⟩
    · rw [es, eK]
      intro k kn klo
      exact h.ord k (by omega) klo
  · intro hp
    have hn1 : 1 ≤ size slots := by omega
    have sn := h.links.slot (size slots) hn1 (Nat.le_refl _)
    have hxi : Nd slots (size slots) ≠ i := by
      intro e; rw [e] at sn; omega
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, by omega, by omega, by omega, by rw [esz]; omega⟩, hxi,
      Pn_lt (by rw [sn]; omega)⟩
    · intro k k1 kn kh
      rw [eN, eP]
      have hk0 : k ≠ 0 := by omega
      have sk := h.links.slot k k1 (by omega)
      have a : Nd slots k ≠ i := by
        intro e; rw [e] at sk; omega
      have b : Nd slots k ≠ Nd slots (size slots) := by
        intro e; rw [e] at sk; omega
      simp [hk0, a, b, sk]
    · intro j hjx hj
      rw [eN]
      rw [eP] at hj ⊢
      by_cases hji : j = i
      · subst hji; simp at hj
      · simp only [upd_apply, hji, ↓reduceIte] at hj ⊢
        have hkj := h.links.hook j hj
        have a : Pn pos j ≠ size slots := by
          intro e; rw [e] at hkj; exact hjx hkj.2.symm
        have b : Pn pos j ≠ Pn pos i := by
          intro e; rw [e] at hkj; omega
        simp only [hj, ↓reduceIte]
        exact ⟨by omega, b, hkj.2⟩
    · intro k kn klo _ _
      rw [eK]
      exact h.ord k (by omega) klo
    · intro k kn kp plo
      rw [eK]
      have o1 := h.ord k (by omega) (by omega)
      have o2 := h.ord (Pn pos i) (by omega) plo
      rw [kp] at o1
      omega

/-- The slot of an element of the heap is a hole for that element. -/
theorem Heap.rekey_ready {slots : Array HeapSlot} {pos : Array UInt32} (h : Heap slots pos)
    {i : Nat} (hin : Pn pos i ≠ 0) :
    Hole slots pos (size slots) 1 (Pn pos i) i := by
  have hk := h.links.hook i hin
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, by omega, hk.1, by omega, h.cap⟩
  · intro k k1 kn kh
    have sk := h.links.slot k k1 kn
    refine ⟨?_, sk⟩
    intro e; rw [e] at sk; omega
  · intro j hj hp
    have hkj := h.links.hook j hp
    refine ⟨hkj.1, ?_, hkj.2⟩
    intro e; rw [e] at hkj; omega
  · intro k kn klo _ _
    exact h.ord k kn klo
  · intro k kn kp plo
    have o1 := h.ord k kn (by omega)
    have o2 := h.ord (Pn pos i) (by omega) plo
    rw [kp] at o1
    omega

/-- A sift result is a heap. -/
theorem Filled.heap {slots slots' : Array HeapSlot} {pos pos' : Array UInt32} {n x : Nat}
    {key : UInt64} (f : Filled slots pos slots' pos' n 1 x key) (hn : size slots = n)
    (cap : n < slots.size) : Heap slots' pos' ∧ size slots' = n := by
  have es : size slots' = n := by unfold size; rw [f.same.zero]; exact hn
  refine ⟨⟨by rw [es, f.same.ssz]; exact cap, by rw [es]; exact f.links, by rw [es]; exact f.ord⟩,
    es⟩

theorem size_hdr {slots : Array HeapSlot} (h0 : 0 < slots.size) (m : UInt32) :
    size (slots.setIfInBounds 0 { (slots.getD 0 (default : HeapSlot)) with node := m })
      = m.toNat := by
  unfold size; rw [Nd_hdr h0]; simp

theorem pow_fuel {fuel : Nat} (hf : 32 ≤ fuel) : 4294967296 ≤ 2 ^ fuel := by
  have h := Nat.pow_le_pow_right (n := 2) (by omega) hf
  have e : (2 : Nat) ^ 32 = 4294967296 := by rfl
  omega

/-- The element in slot `k` has the key in slot `k`. -/
theorem Heap.val_slot {slots : Array HeapSlot} {pos : Array UInt32} (h : Heap slots pos)
    {k : Nat} (k1 : 1 ≤ k) (kn : k ≤ size slots) :
    val slots pos (Nd slots k) = some (K slots k) := by
  have sk := h.links.slot k k1 kn
  have hk0 : k ≠ 0 := by omega
  simp [val, view, sk, hk0]

/-- An element of the heap is the element of its slot. -/
theorem Heap.val_some {slots : Array HeapSlot} {pos : Array UInt32} (h : Heap slots pos)
    {i : Nat} {k : UInt64} (hv : val slots pos i = some k) :
    Pn pos i ≠ 0 ∧ Pn pos i ≤ size slots ∧ Nd slots (Pn pos i) = i ∧ K slots (Pn pos i) = k := by
  unfold val view at hv
  by_cases h0 : Pn pos i = 0
  · simp [h0] at hv
  · simp only [h0, ↓reduceIte, Option.some.injEq] at hv
    have := h.links.hook i h0
    exact ⟨h0, this.1, this.2, hv⟩

/-- No element of the heap has a key below the key of the top slot. -/
theorem Heap.top_min {slots : Array HeapSlot} {pos : Array UInt32} (h : Heap slots pos)
    {i : Nat} {k : UInt64} (hv : val slots pos i = some k) : K slots 1 ≤ k := by
  obtain ⟨h0, hn, _, hk⟩ := h.val_some hv
  rw [← hk, UInt64.le_iff_toNat_le]
  exact h.min _ (by omega) hn

theorem unlink_finish {slots slots' : Array HeapSlot} {pos pos' : Array UInt32}
    (h : Heap slots pos) {i : Nat} (hin : Pn pos i ≠ 0) (m : UInt32)
    (hm : m.toNat = size slots - 1) (hne : Pn pos i ≠ size slots)
    (f : Filled (slots.setIfInBounds 0 { (slots.getD 0 (default : HeapSlot)) with node := m })
      (pos.setIfInBounds i 0) slots' pos' (size slots - 1) 1 (Nd slots (size slots))
      (K slots (size slots))) :
    Heap slots' pos' ∧ size slots' = size slots - 1 ∧ slots'.size = slots.size ∧
      pos'.size = pos.size ∧
      ∀ j, val slots' pos' j = if j = i then none else val slots pos j := by
  have h0 : 0 < slots.size := by have := h.cap; omega
  have hcap := h.cap
  obtain ⟨hv, _, hmid⟩ := h.unlink hin m hm
  obtain ⟨_, hxi, _⟩ := hmid hne
  obtain ⟨hp, es⟩ := f.heap (by rw [size_hdr h0, hm]) (by simp; omega)
  refine ⟨hp, es, by rw [f.same.ssz]; simp, by rw [f.same.psz]; simp, ?_⟩
  intro j
  have hk := h.links.hook i hin
  by_cases hj : j = Nd slots (size slots)
  · subst hj
    simp only [hxi, ↓reduceIte]
    rw [h.val_slot (by omega) (Nat.le_refl _)]
    exact f.self
  · unfold val at *
    rw [f.same.view j hj]
    exact hv j

theorem rekey_finish {slots slots' : Array HeapSlot} {pos pos' : Array UInt32}
    (h : Heap slots pos) {i : Nat} {key : UInt64}
    (f : Filled slots pos slots' pos' (size slots) 1 i key) :
    Heap slots' pos' ∧ size slots' = size slots ∧ slots'.size = slots.size ∧
      pos'.size = pos.size ∧
      ∀ j, val slots' pos' j = if j = i then some key else val slots pos j := by
  obtain ⟨hp, es⟩ := f.heap rfl h.cap
  refine ⟨hp, es, f.same.ssz, f.same.psz, ?_⟩
  intro j
  by_cases hj : j = i
  · subst hj; simp only [↓reduceIte]; exact f.self
  · simp only [hj, ↓reduceIte]; exact f.same.view j hj

/-! ## The operations on the extraction -/

/-- `heap_push` of an element that is not in a heap with room: the result
is a heap that holds the element with the key and every other element with
the key it had. -/
theorem heap_push_spec {slots : Array HeapSlot} {pos : Array UInt32} {i : UInt32} {key : UInt64}
    {fuel : Nat} (h : Heap slots pos) (hout : Pn pos i.toNat = 0) (hi : i.toNat < pos.size)
    (hroom : size slots + 1 < slots.size) (hsz : slots.size ≤ 4294967296) (hf : 32 ≤ fuel) :
    ∃ slots' pos', heap_push slots pos i key fuel = some ((), slots', pos') ∧
      Heap slots' pos' ∧ size slots' = size slots + 1 ∧ slots'.size = slots.size ∧
      pos'.size = pos.size ∧
      ∀ j, val slots' pos' j = if j = i.toNat then some key else val slots pos j := by
  have h0 : 0 < slots.size := by omega
  have hm : ((slots.getD 0 (default : HeapSlot)).node + (1 : UInt32)).toNat = size slots + 1 :=
    add1 _ (by show size slots + 1 < _; omega)
  have inv := h.push_ready hout ((slots.getD 0 (default : HeapSlot)).node + (1 : UInt32)) hroom
  have inv' : Hole (slots.setIfInBounds 0 { (slots.getD 0 (default : HeapSlot)) with
      node := (slots.getD 0 (default : HeapSlot)).node + (1 : UInt32) }) pos (size slots + 1) 1
      ((slots.getD 0 (default : HeapSlot)).node + (1 : UInt32)).toNat i.toNat := by
    rw [hm]; exact inv
  obtain ⟨s', p', e, f⟩ := sift_up_spec (key := key) (fuel := fuel) inv'
    (by intro k kn kh; rw [hm] at kh; omega) hi (by rw [hm]; have := pow_fuel hf; omega)
  refine ⟨s', p', ?_, ?_⟩
  · unfold heap_push
    simp only [e, bind, Option.bind, pure]
  · obtain ⟨hp, es⟩ := f.heap (by rw [size_hdr h0, hm]) (by simp; omega)
    refine ⟨hp, es, by rw [f.same.ssz]; simp, f.same.psz, ?_⟩
    intro j
    by_cases hj : j = i.toNat
    · subst hj; simp only [↓reduceIte]; exact f.self
    · simp only [hj, ↓reduceIte]
      unfold val
      rw [f.same.view j hj, K_hdr h0]

/-- `heap_erase` of an element of the heap: the result is a heap without
it in which every other element has the key it had. -/
theorem heap_erase_spec {slots : Array HeapSlot} {pos : Array UInt32} {i : UInt32} {fuel : Nat}
    (h : Heap slots pos) (hin : Pn pos i.toNat ≠ 0) (hf : 32 ≤ fuel) :
    ∃ slots' pos', heap_erase slots pos i fuel = some ((), slots', pos') ∧
      Heap slots' pos' ∧ size slots' = size slots - 1 ∧ slots'.size = slots.size ∧
      pos'.size = pos.size ∧
      ∀ j, val slots' pos' j = if j = i.toNat then none else val slots pos j := by
  have hk := h.links.hook _ hin
  have hn1 : 1 ≤ size slots := by omega
  have h0 : 0 < slots.size := by have := h.cap; omega
  have hm : ((slots.getD 0 (default : HeapSlot)).node - (1 : UInt32)).toNat = size slots - 1 :=
    sub1 _ hn1
  obtain ⟨hv, hlast, hmid⟩ := h.unlink hin _ hm
  have h2 := pow_fuel hf
  have hlt32 := (slots.getD 0 (default : HeapSlot)).node.toNat_lt
  have hsize : (slots.getD 0 (default : HeapSlot)).node.toNat = size slots := rfl
  unfold heap_erase
  dsimp only
  by_cases hp : pos.getD i.toNat 0 = (slots.getD 0 (default : HeapSlot)).node
  · have hp' : Pn pos i.toNat = size slots := congrArg UInt32.toNat hp
    rw [if_neg (by rw [bne_iff_ne]; exact fun c => c hp)]
    simp only [bind, Option.bind, pure]
    refine ⟨_, _, rfl, hlast hp', by rw [size_hdr h0, hm], by simp, by simp, ?_⟩
    intro j; exact hv j
  · have hp' : Pn pos i.toNat ≠ size slots := fun c => hp (UInt32.toNat_inj.mp c)
    rw [if_pos (by rw [bne_iff_ne]; exact hp)]
    obtain ⟨inv, _, hx⟩ := hmid hp'
    by_cases hlt : (slots.getD (slots.getD 0 (default : HeapSlot)).node.toNat
        (default : HeapSlot)).key < (slots.getD (pos.getD i.toNat 0).toNat (default : HeapSlot)).key
    · rw [if_pos (decide_eq_true hlt)]
      have hlt' : (K slots (size slots)).toNat < (K slots (Pn pos i.toNat)).toNat :=
        UInt64.lt_iff_toNat_lt.mp hlt
      obtain ⟨s', p', e, f⟩ := sift_up_spec (start := pos.getD i.toNat 0)
        (x := (slots.getD (slots.getD 0 (default : HeapSlot)).node.toNat (default : HeapSlot)).node)
        (key := (slots.getD (slots.getD 0 (default : HeapSlot)).node.toNat
          (default : HeapSlot)).key) (fuel := fuel) inv
        (by
          intro k kn kh
          rw [K_hdr h0]
          have kh' : k / 2 = Pn pos i.toNat := kh
          have o := h.ord k (by omega) (by have := inv.h1; omega)
          rw [kh'] at o
          exact Nat.le_trans (Nat.le_of_lt hlt') o)
        (by rw [Array.size_setIfInBounds]; exact hx)
        (by have := (pos.getD i.toNat 0).toNat_lt; omega)
      simp only [e, bind, Option.bind, pure]
      exact ⟨_, _, rfl, unlink_finish h hin _ hm hp' f⟩
    · rw [if_neg (fun c => hlt (of_decide_eq_true c))]
      have hlt' : (K slots (Pn pos i.toNat)).toNat ≤ (K slots (size slots)).toNat := by
        have : ¬ (K slots (size slots)).toNat < (K slots (Pn pos i.toNat)).toNat :=
          fun c => hlt (UInt64.lt_iff_toNat_lt.mpr c)
        omega
      obtain ⟨s', p', e, f⟩ := sift_down_spec (start := pos.getD i.toNat 0)
        (x := (slots.getD (slots.getD 0 (default : HeapSlot)).node.toNat (default : HeapSlot)).node)
        (key := (slots.getD (slots.getD 0 (default : HeapSlot)).node.toNat
          (default : HeapSlot)).key) (fuel := fuel) inv
        (by rw [← hm]; exact size_hdr h0 _)
        (by
          intro plo
          rw [K_hdr h0]
          have o := h.ord (Pn pos i.toNat) hk.1 plo
          exact Nat.le_trans o hlt')
        (by rw [Array.size_setIfInBounds]; exact hx)
        (by
          have h1 := inv.h1
          have : 1 * 2 ^ fuel ≤ (pos.getD i.toNat 0).toNat * 2 ^ fuel :=
            Nat.mul_le_mul_right _ h1
          omega)
      simp only [e, bind, Option.bind, pure]
      exact ⟨_, _, rfl, unlink_finish h hin _ hm hp' f⟩

/-- `heap_pop` on an empty heap returns `NIL` and changes nothing. -/
theorem heap_pop_empty {slots : Array HeapSlot} (pos : Array UInt32) (hz : size slots = 0)
    (fuel : Nat) : heap_pop slots pos fuel = some (NIL, slots, pos) := by
  have hn : (slots.getD 0 (default : HeapSlot)).node = 0 := (eq_zero_iff _).mpr hz
  unfold heap_pop
  dsimp only
  rw [if_pos (by rw [beq_iff_eq]; exact hn)]
  rfl

/-- `heap_pop` on a nonempty heap returns the element of the top slot,
whose key no key of the heap is below, and leaves a heap without it in
which every other element has the key it had. -/
theorem heap_pop_spec {slots : Array HeapSlot} {pos : Array UInt32} {fuel : Nat}
    (h : Heap slots pos) (hne : size slots ≠ 0) (hf : 32 ≤ fuel) :
    ∃ slots' pos', heap_pop slots pos fuel
        = some ((slots.getD 1 (default : HeapSlot)).node, slots', pos') ∧
      Heap slots' pos' ∧ size slots' = size slots - 1 ∧ slots'.size = slots.size ∧
      pos'.size = pos.size ∧
      val slots pos (Nd slots 1) = some (K slots 1) ∧
      (∀ j k, val slots pos j = some k → K slots 1 ≤ k) ∧
      ∀ j, val slots' pos' j = if j = Nd slots 1 then none else val slots pos j := by
  have hn1 : 1 ≤ size slots := by omega
  have h0 : 0 < slots.size := by have := h.cap; omega
  have s1 := h.links.slot 1 (Nat.le_refl _) hn1
  have hin : Pn pos (Nd slots 1) ≠ 0 := by omega
  have hm : ((slots.getD 0 (default : HeapSlot)).node - (1 : UInt32)).toNat = size slots - 1 :=
    sub1 _ hn1
  obtain ⟨hv, hlast, hmid⟩ := h.unlink hin _ hm
  have hnz : ¬ ((slots.getD 0 (default : HeapSlot)).node = 0) :=
    fun c => hne ((eq_zero_iff _).mp c)
  have h2 := pow_fuel hf
  have hlt32 := (slots.getD 0 (default : HeapSlot)).node.toNat_lt
  have hsize : (slots.getD 0 (default : HeapSlot)).node.toNat = size slots := rfl
  have vtop := h.val_slot (Nat.le_refl 1) hn1
  unfold heap_pop
  dsimp only
  rw [if_neg (by rw [beq_iff_eq]; exact hnz)]
  by_cases h1 : (slots.getD 0 (default : HeapSlot)).node > (1 : UInt32)
  · rw [if_pos (decide_eq_true h1)]
    have h1' : 1 < size slots := UInt32.lt_iff_toNat_lt.mp h1
    have hp' : Pn pos (Nd slots 1) ≠ size slots := by omega
    obtain ⟨inv, _, hx⟩ := hmid hp'
    rw [s1] at inv
    obtain ⟨s', p', e, f⟩ := sift_down_spec (start := (1 : UInt32))
      (x := (slots.getD (slots.getD 0 (default : HeapSlot)).node.toNat (default : HeapSlot)).node)
      (key := (slots.getD (slots.getD 0 (default : HeapSlot)).node.toNat
        (default : HeapSlot)).key) (fuel := fuel) inv
      (by rw [← hm]; exact size_hdr h0 _)
      (by intro c; exact absurd c (by decide))
      (by rw [Array.size_setIfInBounds]; exact hx)
      (by show size slots - 1 < 1 * 2 ^ fuel; omega)
    have e' : heap_sift_down
        (slots.setIfInBounds 0 { (slots.getD 0 (default : HeapSlot)) with
          node := (slots.getD 0 (default : HeapSlot)).node - (1 : UInt32) })
        (pos.setIfInBounds (slots.getD 1 (default : HeapSlot)).node.toNat (0 : UInt32)) (1 : UInt32)
        (slots.getD (slots.getD 0 (default : HeapSlot)).node.toNat (default : HeapSlot)).key
        (slots.getD (slots.getD 0 (default : HeapSlot)).node.toNat (default : HeapSlot)).node fuel
        = some ((), s', p') := e
    simp only [e', bind, Option.bind, pure]
    obtain ⟨a, b, c, d, g⟩ := unlink_finish h hin _ hm hp' f
    exact ⟨_, _, rfl, a, b, c, d, vtop, fun j k hjk => h.top_min hjk, g⟩
  · rw [if_neg (fun c => h1 (of_decide_eq_true c))]
    have h1' : ¬ 1 < size slots := fun c => h1 (UInt32.lt_iff_toNat_lt.mpr c)
    have hp' : Pn pos (Nd slots 1) = size slots := by omega
    simp only [bind, Option.bind, pure]
    exact ⟨_, _, rfl, hlast hp', by rw [size_hdr h0, hm], by simp, by simp, vtop,
      fun j k hjk => h.top_min hjk, hv⟩

/-- `heap_update` of an element of the heap: the result is a heap in which
the element has the new key and every other element the key it had. -/
theorem heap_update_spec {slots : Array HeapSlot} {pos : Array UInt32} {i : UInt32} {key : UInt64}
    {fuel : Nat} (h : Heap slots pos) (hin : Pn pos i.toNat ≠ 0) (hf : 32 ≤ fuel) :
    ∃ slots' pos', heap_update slots pos i key fuel = some ((), slots', pos') ∧
      Heap slots' pos' ∧ size slots' = size slots ∧ slots'.size = slots.size ∧
      pos'.size = pos.size ∧
      ∀ j, val slots' pos' j = if j = i.toNat then some key else val slots pos j := by
  have inv := h.rekey_ready hin
  have hi := Pn_lt hin
  have hk := h.links.hook _ hin
  have h2 := pow_fuel hf
  have hlt32 := (slots.getD 0 (default : HeapSlot)).node.toNat_lt
  have hsize : (slots.getD 0 (default : HeapSlot)).node.toNat = size slots := rfl
  unfold heap_update
  dsimp only
  by_cases hlt : key < (slots.getD (pos.getD i.toNat 0).toNat (default : HeapSlot)).key
  · rw [if_pos (decide_eq_true hlt)]
    have hlt' : key.toNat < (K slots (Pn pos i.toNat)).toNat := UInt64.lt_iff_toNat_lt.mp hlt
    obtain ⟨s', p', e, f⟩ := sift_up_spec (start := pos.getD i.toNat 0) (x := i) (key := key)
      (fuel := fuel) inv
      (by
        intro k kn kh
        have kh' : k / 2 = Pn pos i.toNat := kh
        have o := h.ord k kn (by have := inv.h1; omega)
        rw [kh'] at o
        omega)
      hi (by have := (pos.getD i.toNat 0).toNat_lt; omega)
    simp only [e, bind, Option.bind, pure]
    exact ⟨_, _, rfl, rekey_finish h f⟩
  · rw [if_neg (fun c => hlt (of_decide_eq_true c))]
    have hlt' : (K slots (Pn pos i.toNat)).toNat ≤ key.toNat := by
      have : ¬ key.toNat < (K slots (Pn pos i.toNat)).toNat :=
        fun c => hlt (UInt64.lt_iff_toNat_lt.mpr c)
      omega
    obtain ⟨s', p', e, f⟩ := sift_down_spec (start := pos.getD i.toNat 0) (x := i) (key := key)
      (fuel := fuel) inv rfl
      (by
        intro plo
        have o := h.ord (Pn pos i.toNat) hk.1 plo
        exact Nat.le_trans o hlt')
      hi
      (by
        have h1 := inv.h1
        have : 1 * 2 ^ fuel ≤ (pos.getD i.toNat 0).toNat * 2 ^ fuel := Nat.mul_le_mul_right _ h1
        omega)
    simp only [e, bind, Option.bind, pure]
    exact ⟨_, _, rfl, rekey_finish h f⟩

/-- `heap_decrease_key` of an element of the heap to a key that is not
larger than its key: the same result as `heap_update`. -/
theorem heap_decrease_key_spec {slots : Array HeapSlot} {pos : Array UInt32} {i : UInt32}
    {key old : UInt64} {fuel : Nat} (h : Heap slots pos) (hold : val slots pos i.toNat = some old)
    (hle : key ≤ old) (hf : 32 ≤ fuel) :
    ∃ slots' pos', heap_decrease_key slots pos i key fuel = some ((), slots', pos') ∧
      Heap slots' pos' ∧ size slots' = size slots ∧ slots'.size = slots.size ∧
      pos'.size = pos.size ∧
      ∀ j, val slots' pos' j = if j = i.toNat then some key else val slots pos j := by
  obtain ⟨hin, hn, _, hK⟩ := h.val_some hold
  have inv := h.rekey_ready hin
  have hi := Pn_lt hin
  have h2 := pow_fuel hf
  have hle' : key.toNat ≤ (K slots (Pn pos i.toNat)).toNat := by
    rw [hK]; exact UInt64.le_iff_toNat_le.mp hle
  obtain ⟨s', p', e, f⟩ := sift_up_spec (start := pos.getD i.toNat 0) (x := i) (key := key)
    (fuel := fuel) inv
    (by
      intro k kn kh
      have kh' : k / 2 = Pn pos i.toNat := kh
      have o := h.ord k kn (by have := inv.h1; omega)
      rw [kh'] at o
      omega)
    hi (by have := (pos.getD i.toNat 0).toNat_lt; omega)
  unfold heap_decrease_key
  simp only [e, bind, Option.bind, pure]
  exact ⟨_, _, rfl, rekey_finish h f⟩

/-! ## Queries and initialization -/

theorem heap_size_spec (slots : Array HeapSlot) (fuel : Nat) :
    ∃ n : UInt32, heap_size slots fuel = some (n, slots) ∧ n.toNat = size slots :=
  ⟨_, rfl, rfl⟩

theorem heap_top_empty {slots : Array HeapSlot} (hz : size slots = 0) (fuel : Nat) :
    heap_top slots fuel = some (NIL, slots) := by
  have hn : (slots.getD 0 (default : HeapSlot)).node = 0 := (eq_zero_iff _).mpr hz
  unfold heap_top
  rw [if_pos (by rw [beq_iff_eq]; exact hn)]
  rfl

/-- `heap_top` on a nonempty heap returns the element `heap_pop` would
remove (`heap_pop_spec`: its key is a least key). -/
theorem heap_top_spec {slots : Array HeapSlot} (hne : size slots ≠ 0) (fuel : Nat) :
    heap_top slots fuel = some ((slots.getD 1 (default : HeapSlot)).node, slots) := by
  have hnz : ¬ ((slots.getD 0 (default : HeapSlot)).node = 0) :=
    fun c => hne ((eq_zero_iff _).mp c)
  unfold heap_top
  rw [if_neg (by rw [beq_iff_eq]; exact hnz)]
  rfl

/-- `heap_key` returns the key of an element of the heap. -/
theorem heap_key_spec {slots : Array HeapSlot} {pos : Array UInt32} {i : UInt32} {k : UInt64}
    (hv : val slots pos i.toNat = some k) (fuel : Nat) :
    heap_key slots pos i fuel = some (k, slots, pos) := by
  unfold val view at hv
  by_cases h0 : Pn pos i.toNat = 0
  · simp [h0] at hv
  · simp only [h0, ↓reduceIte, Option.some.injEq] at hv
    unfold heap_key
    rw [← hv]
    rfl

/-- `heap_contains` answers whether the element has a key in the abstract
value. -/
theorem heap_contains_spec (slots : Array HeapSlot) (pos : Array UInt32) (i : UInt32)
    (fuel : Nat) :
    ∃ b, heap_contains pos i fuel = some (b, pos) ∧
      (b = true ↔ val slots pos i.toNat ≠ none) := by
  refine ⟨_, rfl, ?_⟩
  rw [bne_iff_ne, Ne, eq_zero_iff]
  show ¬ Pn pos i.toNat = 0 ↔ _
  unfold val view
  by_cases h0 : Pn pos i.toNat = 0
  · rw [if_pos h0]; exact ⟨fun c => absurd h0 c, fun c => absurd rfl c⟩
  · rw [if_neg h0]; exact ⟨fun _ => by simp, fun _ => h0⟩

/-- `heap_init` over an all-zero hook array gives the empty heap. -/
theorem heap_init_spec {slots : Array HeapSlot} {pos : Array UInt32} (h0 : 0 < slots.size)
    (hz : ∀ i, Pn pos i = 0) (fuel : Nat) :
    ∃ slots', heap_init slots fuel = some ((), slots') ∧ Heap slots' pos ∧ size slots' = 0 ∧
      slots'.size = slots.size ∧ ∀ j, val slots' pos j = none := by
  refine ⟨_, rfl, ?_⟩
  have es : size (slots.setIfInBounds 0 ({ key := (0 : UInt64), node := (0 : UInt32) } : HeapSlot))
      = 0 := by
    unfold size; rw [Nd_set h0]; simp
  refine ⟨⟨by rw [es]; simpa using h0, ⟨?_, ?_⟩, ?_⟩, es, by simp, ?_⟩
  · intro k k1 kn; rw [es] at kn; omega
  · intro j hj; exact absurd (hz j) hj
  · intro k kn klo; rw [es] at kn; omega
  · intro j; simp [val, view, hz j]

theorem hooks_loop (n : UInt32) : ∀ (fuel : Nat) (pos : Array UInt32) (i : UInt32),
    n.toNat = pos.size → i.toNat ≤ n.toNat → n.toNat - i.toNat < fuel →
    (∀ j, j < i.toNat → Pn pos j = 0) →
    ∃ pos' i', heap_hooks_init.loop1 pos n i fuel = some (pos', i') ∧ pos'.size = pos.size ∧
      ∀ j, Pn pos' j = 0 := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ h; omega
  | succ fuel ih =>
    intro pos i hn hle hf hz
    rw [heap_hooks_init.loop1]
    by_cases hlt : i < n
    · rw [if_pos (decide_eq_true hlt)]
      dsimp only
      have hlt' : i.toNat < n.toNat := UInt32.lt_iff_toNat_lt.mp hlt
      have hn32 := n.toNat_lt
      have e1 : (i + (1 : UInt32)).toNat = i.toNat + 1 := add1 _ (by omega)
      obtain ⟨p', i', e, sz, z⟩ := ih (pos.setIfInBounds i.toNat (0 : UInt32)) (i + (1 : UInt32))
        (by simpa using hn) (by omega) (by omega)
        (by
          intro j hj
          rw [Pn_set (by omega)]
          by_cases hji : j = i.toNat
          · simp [hji]
          · simp only [upd_apply, hji, ↓reduceIte]; exact hz j (by omega))
      exact ⟨p', i', e, by simpa using sz, z⟩
    · rw [if_neg (fun c => hlt (of_decide_eq_true c))]
      have hlt' : ¬ i.toNat < n.toNat := fun c => hlt (UInt32.lt_iff_toNat_lt.mpr c)
      refine ⟨pos, i, rfl, rfl, ?_⟩
      intro j
      by_cases hj : j < i.toNat
      · exact hz j hj
      · apply Classical.byContradiction
        intro c
        have := Pn_lt c
        omega

/-- `heap_hooks_init` zeroes every hook. -/
theorem heap_hooks_init_spec {pos : Array UInt32} (hsz : pos.size < 4294967296) {fuel : Nat}
    (hf : pos.size < fuel) :
    ∃ pos', heap_hooks_init pos fuel = some ((), pos') ∧ pos'.size = pos.size ∧
      ∀ j, Pn pos' j = 0 := by
  have hn : pos.size.toUInt32.toNat = pos.size := by
    simp [Nat.toUInt32]; omega
  obtain ⟨p', i', e, sz, z⟩ := hooks_loop pos.size.toUInt32 fuel pos (0 : UInt32) hn
    (Nat.zero_le _) (by rw [hn]; exact hf) (by intro j hj; exact absurd hj (Nat.not_lt_zero _))
  unfold heap_hooks_init
  simp only [e, bind, Option.bind, pure]
  exact ⟨_, rfl, sz, z⟩

end Oak.Stdlib.Intrusive.Heap
