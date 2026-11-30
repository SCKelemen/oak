import Oak.Stdlib.IntrusiveHeapValidate

/-!
# Oak.Stdlib.IntrusiveHeapBuild — `heap_build` on the extraction

`heap_build_spec`: on an empty heap, for items that are distinct and in
range of the hook array, fewer than `len(slots)`, with fuel at least the
number of items plus 34, `heap_build` returns a heap whose elements are
exactly the items, item `j` with key `keys[j]`. `heap_build_perm` is the
multiset form. The first loop (`b1_loop`) fills the slots in item order
(`Built`); the second (`b2_loop`) sifts down from the last parent to the
root, with heap order holding for every parent after the current one.

Keys are read as 0 past the end of `keys`, where compiled code traps, so
`len(keys) >= len(items)` is not a hypothesis. Distinctness of the items is
needed and not checked (`build_duplicate_rejected` in
`IntrusiveHeapSafe.lean`).
-/

namespace Oak.Stdlib.Intrusive.Heap

open Oak.Stdlib.Intrusive

/-! ## `heap_build` -/

/-- One more slot for an element that is not in the heap. -/
theorem Links.grow {Nd Pn : Nat → Nat} {n x : Nat} (lk : Links Nd Pn n) (hx : Pn x = 0) :
    Linked Nd Pn (n + 1) (n + 1) x := by
  constructor
  · intro k k1 kn kh
    have := lk.slot k k1 (by omega)
    refine ⟨?_, this⟩
    intro e; rw [e] at this; omega
  · intro i _ hi
    have := lk.hook i hi
    exact ⟨by omega, by omega, this.2⟩

/-- An occupied slot seen as a hole for its own element. -/
theorem Links.hole {Nd Pn : Nat → Nat} {n p : Nat} (lk : Links Nd Pn n) (p1 : 1 ≤ p)
    (pn : p ≤ n) : Linked Nd Pn n p (Nd p) := by
  have sp := lk.slot p p1 pn
  constructor
  · intro k k1 kn kh
    have sk := lk.slot k k1 kn
    refine ⟨?_, sk⟩
    intro e; rw [e] at sk; omega
  · intro i hi h0
    have hk := lk.hook i h0
    refine ⟨hk.1, ?_, hk.2⟩
    intro e; rw [e] at hk; exact hi hk.2.symm

/-- The state of the first loop of `heap_build` after `k` items. -/
structure Built (slots : Array HeapSlot) (pos : Array UInt32) (items : Array UInt32)
    (keys : Array UInt64) (k : Nat) : Prop where
  links : Links (Nd slots) (Pn pos) k
  item : ∀ j, j < k → Nd slots (j + 1) = (items.getD j 0).toNat ∧ K slots (j + 1) = keys.getD j 0

theorem b1_loop {pos0 : Nat} (items : Array UInt32) (keys : Array UInt64) (n : UInt32)
    (hn : n.toNat = items.size)
    (hin : ∀ j, j < items.size → (items.getD j 0).toNat < pos0)
    (hd : ∀ a b, a < items.size → b < items.size → items.getD a 0 = items.getD b 0 → a = b) :
    ∀ (fuel : Nat) (slots : Array HeapSlot) (pos : Array UInt32) (k : UInt32),
    Built slots pos items keys k.toNat → pos.size = pos0 → k.toNat ≤ items.size →
    items.size < slots.size → slots.size ≤ 4294967296 → items.size - k.toNat < fuel →
    ∃ slots' pos' k', heap_build.loop1 slots pos items keys n k fuel = some (slots', pos', k') ∧
      Built slots' pos' items keys items.size ∧ slots'.size = slots.size ∧
      pos'.size = pos.size ∧ Nd slots' 0 = Nd slots 0 := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ h; omega
  | succ fuel ih =>
    intro slots pos k b hps hk hlen hsz hf
    rw [heap_build.loop1]
    by_cases hlt : k < n
    · rw [if_pos (decide_eq_true hlt)]
      dsimp only
      have hlt' : k.toNat < items.size := by rw [← hn]; exact UInt32.lt_iff_toNat_lt.mp hlt
      have e1 : (k + (1 : UInt32)).toNat = k.toNat + 1 := add1 _ (by omega)
      have hx : (items.getD k.toNat 0).toNat < pos.size := by rw [hps]; exact hin _ hlt'
      have hx0 : Pn pos (items.getD k.toNat 0).toNat = 0 := by
        apply Classical.byContradiction
        intro c
        have hk' := b.links.hook _ c
        have hp1 : 1 ≤ Pn pos (items.getD k.toNat 0).toNat := by omega
        have hit := (b.item (Pn pos (items.getD k.toNat 0).toNat - 1) (by omega)).1
        rw [show Pn pos (items.getD k.toNat 0).toNat - 1 + 1
          = Pn pos (items.getD k.toNat 0).toNat from by omega, hk'.2] at hit
        have := hd _ _ hlt' (by omega) (UInt32.toNat_inj.mp hit)
        omega
      have eK := K_set (slots := slots) (k := (k + (1 : UInt32)).toNat) (by omega)
        ({ key := keys.getD k.toNat (0 : UInt64), node := items.getD k.toNat (0 : UInt32) } : HeapSlot)
      have eN := Nd_set (slots := slots) (k := (k + (1 : UInt32)).toNat) (by omega)
        ({ key := keys.getD k.toNat (0 : UInt64), node := items.getD k.toNat (0 : UInt32) } : HeapSlot)
      have eP := Pn_set hx (k + (1 : UInt32))
      have b' : Built
          (slots.setIfInBounds (k + (1 : UInt32)).toNat
            ({ key := keys.getD k.toNat (0 : UInt64), node := items.getD k.toNat (0 : UInt32) }
              : HeapSlot))
          (pos.setIfInBounds (items.getD k.toNat (0 : UInt32)).toNat (k + (1 : UInt32))) items keys
          (k + (1 : UInt32)).toNat := by
        refine ⟨?_, ?_⟩
        · rw [eN, eP, e1]
          exact (b.links.grow hx0).fill (by omega) (Nat.le_refl _)
        · rw [eN, eK, e1]
          intro j hj
          by_cases hjk : j = k.toNat
          · subst hjk; simp
          · have : j + 1 ≠ k.toNat + 1 := by omega
            simp only [upd_apply, this, ↓reduceIte]
            exact b.item j (by omega)
      obtain ⟨s', p', k', e, bb, ss, ps, z⟩ := ih _ _ _ b' (by simpa using hps) (by omega)
        (by simpa using hlen) (by simpa using hsz) (by omega)
      refine ⟨s', p', k', e, bb, by simpa using ss, by simpa using ps, ?_⟩
      rw [z, eN, e1]
      simp
    · rw [if_neg (fun c => hlt (of_decide_eq_true c))]
      have hlt' : ¬ k.toNat < items.size := by
        rw [← hn]; exact fun c => hlt (UInt32.lt_iff_toNat_lt.mpr c)
      have : k.toNat = items.size := by omega
      exact ⟨slots, pos, k, rfl, by rw [← this]; exact b, rfl, rfl, rfl⟩

theorem b2_loop {N : Nat} : ∀ (fuel : Nat) (slots : Array HeapSlot) (pos : Array UInt32)
    (j : UInt32), Links (Nd slots) (Pn pos) N → Ord (K slots) N (j.toNat + 1) →
    Nd slots 0 = N → N < slots.size → j.toNat ≤ N / 2 → j.toNat + 33 ≤ fuel →
    ∃ slots' pos' j', heap_build.loop2 slots pos j fuel = some (slots', pos', j') ∧
      Links (Nd slots') (Pn pos') N ∧ Ord (K slots') N 1 ∧ Nd slots' 0 = N ∧
      slots'.size = slots.size ∧ pos'.size = pos.size ∧
      ∀ i, view (K slots') (Pn pos') i = view (K slots) (Pn pos) i := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ h; omega
  | succ fuel ih =>
    intro slots pos j lk od hN hcap hj hf
    rw [heap_build.loop2]
    by_cases hz : j = 0
    · rw [if_neg (by rw [bne_iff_ne]; exact fun c => c hz)]
      have : j.toNat = 0 := (eq_zero_iff _).mp hz
      rw [this] at od
      exact ⟨slots, pos, j, rfl, lk, od, hN, rfl, rfl, fun _ => rfl⟩
    · rw [if_pos (by rw [bne_iff_ne]; exact hz)]
      dsimp only
      have hj1 : 1 ≤ j.toNat := by
        have : j.toNat ≠ 0 := fun c => hz ((eq_zero_iff _).mpr c)
        omega
      have hjn : j.toNat ≤ N := by omega
      have sj := lk.slot j.toNat hj1 hjn
      have inv : Hole slots pos N j.toNat j.toNat (Nd slots j.toNat) := by
        refine ⟨lk.hole hj1 hjn, ⟨?_, ?_⟩, hj1, hjn, Nat.le_refl _, hcap⟩
        · intro k kn klo kh kp
          exact od k kn (by omega)
        · intro k kn kp plo
          omega
      have h2 := pow_fuel (fuel := fuel) (by omega)
      have hN32 : N < 4294967296 := by
        rw [← hN]; exact (slots.getD 0 (default : HeapSlot)).node.toNat_lt
      obtain ⟨s', p', e, f⟩ := sift_down_spec (start := j)
        (x := (slots.getD j.toNat (default : HeapSlot)).node)
        (key := (slots.getD j.toNat (default : HeapSlot)).key) (fuel := fuel) inv hN
        (by intro c; omega) (Pn_lt (by show Pn pos (Nd slots j.toNat) ≠ 0; rw [sj]; omega))
        (by
          have : 1 * 2 ^ fuel ≤ j.toNat * 2 ^ fuel := Nat.mul_le_mul_right _ hj1
          omega)
      simp only [e, bind, Option.bind]
      have e1 : (j - (1 : UInt32)).toNat = j.toNat - 1 := sub1 _ hj1
      obtain ⟨s2, p2, j2, e2, lk2, od2, n2, ss2, ps2, v2⟩ := ih s' p' (j - (1 : UInt32)) f.links
        (by rw [e1, show j.toNat - 1 + 1 = j.toNat from by omega]; exact f.ord)
        (by rw [f.same.zero]; exact hN) (by rw [f.same.ssz]; exact hcap) (by omega) (by omega)
      refine ⟨s2, p2, j2, e2, lk2, od2, n2, by rw [ss2, f.same.ssz], by rw [ps2, f.same.psz], ?_⟩
      intro i
      rw [v2]
      by_cases hi : i = Nd slots j.toNat
      · rw [hi]
        have hne : j.toNat ≠ 0 := by omega
        have : view (K slots) (Pn pos) (Nd slots j.toNat) = some (K slots j.toNat) := by
          simp [view, sj, hne]
        rw [this]
        exact f.self
      · exact f.same.view i hi

/-- `heap_build` on an empty heap with distinct in-range items and room:
the result is a heap of exactly the items, each with its key. Keys are read
as 0 past the end of `keys`, where compiled code traps. -/
theorem heap_build_spec {slots : Array HeapSlot} {pos : Array UInt32} {items : Array UInt32}
    {keys : Array UInt64} {fuel : Nat} (h : Heap slots pos) (hz : size slots = 0)
    (hlen : items.size < slots.size) (hsz : slots.size ≤ 4294967296)
    (hin : ∀ j, j < items.size → (items.getD j 0).toNat < pos.size)
    (hd : ∀ a b, a < items.size → b < items.size → items.getD a 0 = items.getD b 0 → a = b)
    (hf : items.size + 34 ≤ fuel) :
    ∃ slots' pos', heap_build slots pos items keys fuel = some ((), slots', pos') ∧
      Heap slots' pos' ∧ size slots' = items.size ∧ slots'.size = slots.size ∧
      pos'.size = pos.size ∧
      (∀ j, j < items.size → val slots' pos' (items.getD j 0).toNat = some (keys.getD j 0)) ∧
      (∀ i k, val slots' pos' i = some k → ∃ j, j < items.size ∧ i = (items.getD j 0).toNat) := by
  have hn : items.size.toUInt32.toNat = items.size := by
    simp [Nat.toUInt32]; omega
  have b0 : Built slots pos items keys (0 : UInt32).toNat := by
    refine ⟨?_, ?_⟩
    · have := h.links; rw [hz] at this; exact this
    · intro j hj; exact absurd hj (Nat.not_lt_zero _)
  obtain ⟨s1, p1, k1, e1, b1, ss1, ps1, z1⟩ := b1_loop items keys _ hn hin hd fuel slots pos
    (0 : UInt32) b0 rfl (Nat.zero_le _) hlen hsz (by show items.size - 0 < fuel; omega)
  have h01 : 0 < s1.size := by omega
  have lk2 : Links (Nd (s1.setIfInBounds 0 { (s1.getD 0 (default : HeapSlot)) with
      node := items.size.toUInt32 })) (Pn p1) items.size := by
    rw [Nd_hdr h01]
    constructor
    · intro k k1 kn
      have hk0 : k ≠ 0 := by omega
      simp only [upd_apply, hk0, ↓reduceIte]
      exact b1.links.slot k k1 kn
    · intro i hi
      have := b1.links.hook i hi
      simp only [upd_apply, hi, ↓reduceIte]
      exact this
  have e3 : (items.size.toUInt32 >>> (1 : UInt32)).toNat = items.size / 2 := by rw [shr1, hn]
  obtain ⟨s2, p2, j2, e2, lk, od, n2, ss2, ps2, v2⟩ := b2_loop (N := items.size) fuel
    (s1.setIfInBounds 0 { (s1.getD 0 (default : HeapSlot)) with node := items.size.toUInt32 })
    p1 (items.size.toUInt32 >>> (1 : UInt32)) lk2
    (by intro k kn klo; rw [e3] at klo; omega)
    (by have := size_hdr h01 items.size.toUInt32; rw [hn] at this; exact this) (by simp; omega) (by rw [e3]; omega)
    (by rw [e3]; omega)
  unfold heap_build
  simp only [e1, e2, bind, Option.bind, pure]
  have hv : ∀ i, val s2 p2 i = view (K s1) (Pn p1) i := by
    intro i; unfold val; rw [v2, K_hdr h01]
  refine ⟨s2, p2, rfl, ⟨?_, ?_, ?_⟩, n2, by rw [ss2]; simpa using ss1, by rw [ps2, ps1], ?_, ?_⟩
  · show Nd s2 0 < s2.size
    rw [n2, ss2]; simp; omega
  · show Links (Nd s2) (Pn p2) (Nd s2 0)
    rw [n2]; exact lk
  · show Ord (K s2) (Nd s2 0) 1
    rw [n2]; exact od
  · intro j hj
    rw [hv]
    have it := b1.item j hj
    have sl := b1.links.slot (j + 1) (by omega) (by omega)
    rw [it.1] at sl
    have hne : Pn p1 (items.getD j 0).toNat ≠ 0 := by rw [sl]; omega
    unfold view
    rw [if_neg hne, sl, it.2]
  · intro i k hik
    rw [hv] at hik
    unfold view at hik
    by_cases h0 : Pn p1 i = 0
    · simp [h0] at hik
    · have hk := b1.links.hook i h0
      have it := b1.item (Pn p1 i - 1) (by omega)
      rw [show Pn p1 i - 1 + 1 = Pn p1 i from by omega, hk.2] at it
      exact ⟨Pn p1 i - 1, by omega, it.1⟩

/-- `heap_build` gives the multiset of the items with their keys. -/
theorem heap_build_perm {slots : Array HeapSlot} {pos : Array UInt32} {items : Array UInt32}
    {keys : Array UInt64} {fuel : Nat} (h : Heap slots pos) (hz : size slots = 0)
    (hlen : items.size < slots.size) (hsz : slots.size ≤ 4294967296)
    (hin : ∀ j, j < items.size → (items.getD j 0).toNat < pos.size)
    (hd : ∀ a b, a < items.size → b < items.size → items.getD a 0 = items.getD b 0 → a = b)
    (hf : items.size + 34 ≤ fuel) :
    ∃ slots' pos', heap_build slots pos items keys fuel = some ((), slots', pos') ∧
      Heap slots' pos' ∧
      (entries slots').Perm ((List.range items.size).map
        (fun j => ({ key := keys.getD j 0, node := items.getD j 0 } : HeapSlot))) := by
  obtain ⟨s', p', e, hp, _, _, _, hv1, hv2⟩ := heap_build_spec (keys := keys) h hz hlen hsz hin hd hf
  refine ⟨s', p', e, hp, ?_⟩
  have hnd : ((List.range items.size).map
      (fun j => ({ key := keys.getD j 0, node := items.getD j 0 } : HeapSlot))).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (List.nodup_range (n := items.size))
    intro a b ha hb hab e
    rw [List.mem_range] at ha hb
    simp only [HeapSlot.mk.injEq] at e
    exact hab (hd a b ha hb e.2)
  rw [List.perm_ext_iff_of_nodup hp.nodup_entries hnd]
  intro s
  rw [hp.mem_entries, List.mem_map]
  constructor
  · intro hs
    obtain ⟨j, hj, e⟩ := hv2 _ _ hs
    refine ⟨j, List.mem_range.mpr hj, ?_⟩
    have := hv1 j hj
    rw [← e, hs] at this
    have e' : s.node = items.getD j 0 := UInt32.toNat_inj.mp e
    cases s
    simp only [Option.some.injEq] at this e'
    rw [this, e']
  · rintro ⟨j, hj, rfl⟩
    exact hv1 j (List.mem_range.mp hj)

end Oak.Stdlib.Intrusive.Heap
