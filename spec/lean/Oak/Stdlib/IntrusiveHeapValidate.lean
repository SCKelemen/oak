import Oak.Stdlib.IntrusiveHeap

/-!
# Oak.Stdlib.IntrusiveHeapValidate — `heap_validate` decides the invariant; the multiset

- `heap_validate_decides`: for every heap array and hook array whose sizes
  fit `u32`, with fuel above the sum of the sizes, `heap_validate` returns,
  changes neither array, and answers `true` exactly when `Heap` holds. The
  validator checks the hook half of the links by counting nonzero hooks;
  `links_iff_count` is the pigeonhole argument that this is the same
  (`length_le_of_nodup_subset`, `subset_of_nodup_length`).
- `entries slots`: the occupied slots as a list; up to `List.Perm` the
  multiset of (key, element) pairs. `Heap.mem_entries` (an entry is in it
  exactly when `val` gives its element its key), `Heap.nodup_entries`.
- The operations as multiset operations: `heap_push_perm` (the entry is
  added), `heap_pop_perm` (an entry with a least key is removed and its
  element returned), `heap_erase_perm` (the entry of the element is
  removed), `heap_update_perm` and `heap_decrease_key_perm` (the entry of
  the element is exchanged; `rest` is the entries of the other elements).
-/

namespace Oak.Stdlib.Intrusive.Heap

open Oak.Stdlib.Intrusive

/-! ## Counting distinct indices -/

theorem length_le_of_nodup_subset : ∀ {A B : List Nat}, A.Nodup → (∀ a ∈ A, a ∈ B) →
    A.length ≤ B.length := by
  intro A
  induction A with
  | nil => intro B _ _; simp
  | cons a A ih =>
    intro B hA hsub
    have ha : a ∈ B := hsub a (by simp)
    have hA' := List.nodup_cons.mp hA
    have h1 : A.length ≤ (B.erase a).length := by
      apply ih hA'.2
      intro b hb
      have hne : b ≠ a := fun e => hA'.1 (e ▸ hb)
      exact (List.mem_erase_of_ne hne).mpr (hsub b (by simp [hb]))
    rw [List.length_erase_of_mem ha] at h1
    have : 0 < B.length := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

theorem subset_of_nodup_length : ∀ {M L : List Nat}, M.Nodup → (∀ a ∈ M, a ∈ L) →
    L.length ≤ M.length → ∀ a ∈ L, a ∈ M := by
  intro M
  induction M with
  | nil =>
    intro L _ _ hlen a ha
    have : 0 < L.length := List.length_pos_of_mem ha
    simp only [List.length_nil] at hlen
    omega
  | cons a M ih =>
    intro L hM hsub hlen c hc
    have ha : a ∈ L := hsub a (by simp)
    have hM' := List.nodup_cons.mp hM
    by_cases hca : c = a
    · simp [hca]
    · have h1 : ∀ b ∈ M, b ∈ L.erase a := by
        intro b hb
        have hne : b ≠ a := fun e => hM'.1 (e ▸ hb)
        exact (List.mem_erase_of_ne hne).mpr (hsub b (by simp [hb]))
      have h2 : (L.erase a).length ≤ M.length := by
        rw [List.length_erase_of_mem ha]
        simp only [List.length_cons] at hlen
        omega
      have := ih hM'.2 h1 h2 c ((List.mem_erase_of_ne hca).mpr hc)
      simp [this]

/-- The elements with a nonzero hook among the first `m`. -/
def linked (pos : Array UInt32) (m : Nat) : List Nat :=
  (List.range m).filter (fun i => decide (Pn pos i ≠ 0))

theorem linked_nodup (pos : Array UInt32) (m : Nat) : (linked pos m).Nodup :=
  List.Pairwise.filter _ List.nodup_range

theorem mem_linked {pos : Array UInt32} {m i : Nat} :
    i ∈ linked pos m ↔ i < m ∧ Pn pos i ≠ 0 := by
  simp [linked]

theorem linked_succ (pos : Array UInt32) (m : Nat) :
    (linked pos (m + 1)).length = (linked pos m).length + (if Pn pos m ≠ 0 then 1 else 0) := by
  unfold linked
  rw [List.range_succ, List.filter_append, List.length_append]
  by_cases h : Pn pos m ≠ 0 <;> simp [h]

theorem linked_le (pos : Array UInt32) (m : Nat) : (linked pos m).length ≤ m := by
  have := List.length_filter_le (fun i => decide (Pn pos i ≠ 0)) (List.range m)
  simpa [linked] using this

/-- The elements of the slots `1..n`. -/
def members (slots : Array HeapSlot) (n : Nat) : List Nat :=
  (List.range' 1 n).map (Nd slots)

theorem mem_members {slots : Array HeapSlot} {n i : Nat} :
    i ∈ members slots n ↔ ∃ k, 1 ≤ k ∧ k ≤ n ∧ Nd slots k = i := by
  simp only [members, List.mem_map, List.mem_range'_1]
  constructor
  · rintro ⟨k, ⟨k1, kn⟩, e⟩; exact ⟨k, k1, by omega, e⟩
  · rintro ⟨k, k1, kn, e⟩; exact ⟨k, ⟨k1, by omega⟩, e⟩

theorem members_nodup {slots : Array HeapSlot} {pos : Array UInt32} {n : Nat}
    (hs : ∀ k, 1 ≤ k → k ≤ n → Pn pos (Nd slots k) = k) : (members slots n).Nodup := by
  unfold members
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  refine List.Pairwise.imp_of_mem ?_ (List.nodup_range' (s := 1) (n := n) 1)
  intro a b ha hb hab e
  rw [List.mem_range'_1] at ha hb
  have h1 := hs a ha.1 (by omega)
  have h2 := hs b hb.1 (by omega)
  rw [e] at h1
  omega

/-- The links of a heap, by counting: the slot half and `n` nonzero hooks
give the hook half. -/
theorem links_iff_count {slots : Array HeapSlot} {pos : Array UInt32} {n : Nat} :
    Links (Nd slots) (Pn pos) n ↔
      (∀ k, 1 ≤ k → k ≤ n → Pn pos (Nd slots k) = k) ∧ (linked pos pos.size).length = n := by
  constructor
  · intro lk
    refine ⟨lk.slot, ?_⟩
    have hM := members_nodup (slots := slots) (pos := pos) (n := n) lk.slot
    have hlen : (members slots n).length = n := by simp [members]
    have a : (members slots n).length ≤ (linked pos pos.size).length := by
      apply length_le_of_nodup_subset hM
      intro i hi
      obtain ⟨k, k1, kn, e⟩ := mem_members.mp hi
      have := lk.slot k k1 kn
      rw [e] at this
      exact mem_linked.mpr ⟨Pn_lt (by omega), by omega⟩
    have b : (linked pos pos.size).length ≤ (members slots n).length := by
      apply length_le_of_nodup_subset (linked_nodup _ _)
      intro i hi
      have h0 := (mem_linked.mp hi).2
      have hk := lk.hook i h0
      exact mem_members.mpr ⟨Pn pos i, by omega, hk.1, hk.2⟩
    omega
  · rintro ⟨hs, hc⟩
    refine ⟨hs, ?_⟩
    intro i h0
    have hM := members_nodup (slots := slots) (pos := pos) (n := n) hs
    have hlen : (members slots n).length = n := by simp [members]
    have sub : ∀ a ∈ members slots n, a ∈ linked pos pos.size := by
      intro a ha
      obtain ⟨k, k1, kn, e⟩ := mem_members.mp ha
      have := hs k k1 kn
      rw [e] at this
      exact mem_linked.mpr ⟨Pn_lt (by omega), by omega⟩
    have := subset_of_nodup_length hM sub (by omega) i (mem_linked.mpr ⟨Pn_lt h0, h0⟩)
    obtain ⟨k, k1, kn, e⟩ := mem_members.mp this
    have hk := hs k k1 kn
    rw [e] at hk
    rw [hk]
    exact ⟨kn, e⟩

/-! ## `heap_validate` -/

/-- What the first loop of `heap_validate` checks at slot `k`. -/
def SlotOk (slots : Array HeapSlot) (pos : Array UInt32) (k : Nat) : Prop :=
  Nd slots k < pos.size ∧ Pn pos (Nd slots k) = k ∧
    (1 < k → (K slots (k / 2)).toNat ≤ (K slots k).toNat)

/-- The check of one slot, as extracted. -/
def chkM (slots : Array HeapSlot) (pos : Array UInt32) (hooks k : UInt32) (ok : Bool) :
    Option Bool :=
  (if (decide ((slots.getD k.toNat (default : HeapSlot)).node >= hooks)) then (do
          let ok := false
          pure ok)
        else (do
          let ok ← (if ((pos.getD (slots.getD k.toNat (default : HeapSlot)).node.toNat (0 : UInt32)) != k) then (do
              let ok := false
              pure ok)
            else (do
              pure ok))
          let ok ← (if ((decide (k > (1 : UInt32))) && (decide ((slots.getD k.toNat (default : HeapSlot)).key < (slots.getD (k >>> (1 : UInt32)).toNat (default : HeapSlot)).key))) then (do
              let ok := false
              pure ok)
            else (do
              pure ok))
          pure ok))

theorem v1_eq (slots : Array HeapSlot) (pos : Array UInt32) (hooks n : UInt32) (ok : Bool)
    (k : UInt32) (fuel : Nat) :
    heap_validate.loop1 slots pos hooks n ok k (fuel + 1) =
      if (ok && (decide (k <= n))) then
        (chkM slots pos hooks k ok).bind
          (fun ok => heap_validate.loop1 slots pos hooks n ok (k + (1 : UInt32)) fuel)
      else some (ok, k) := by
  rw [heap_validate.loop1]
  rfl

theorem chk_spec (slots : Array HeapSlot) (pos : Array UInt32) {hooks : UInt32}
    (hh : hooks.toNat = pos.size) (k : UInt32) :
    ∃ b, chkM slots pos hooks k true = some b ∧ (b = true ↔ SlotOk slots pos k.toNat) := by
  unfold chkM SlotOk
  by_cases c1 : (slots.getD k.toNat (default : HeapSlot)).node >= hooks
  · rw [if_pos (decide_eq_true c1)]
    refine ⟨false, rfl, ?_⟩
    have : pos.size ≤ Nd slots k.toNat := by
      rw [← hh]; exact UInt32.le_iff_toNat_le.mp c1
    constructor
    · intro h; cases h
    · intro h; omega
  · rw [if_neg (fun c => c1 (of_decide_eq_true c))]
    have c1' : Nd slots k.toNat < pos.size := by
      have : ¬ hooks.toNat ≤ Nd slots k.toNat := fun c => c1 (UInt32.le_iff_toNat_le.mpr c)
      omega
    by_cases c2 : (pos.getD (slots.getD k.toNat (default : HeapSlot)).node.toNat (0 : UInt32)) = k
    · have c2' : Pn pos (Nd slots k.toNat) = k.toNat := congrArg UInt32.toNat c2
      rw [if_neg (by rw [bne_iff_ne]; exact fun c => c c2)]
      simp only [bind, Option.bind, pure]
      by_cases c3 : ((decide (k > (1 : UInt32))) && (decide ((slots.getD k.toNat (default : HeapSlot)).key < (slots.getD (k >>> (1 : UInt32)).toNat (default : HeapSlot)).key))) = true
      · rw [if_pos c3]
        refine ⟨false, rfl, ?_⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt, UInt32.lt_iff_toNat_lt,
          UInt64.lt_iff_toNat_lt, shr1] at c3
        constructor
        · intro h; cases h
        · intro h
          have h3 := h.2.2 c3.1
          have h4 : (K slots k.toNat).toNat < (K slots (k.toNat / 2)).toNat := c3.2
          omega
      · rw [if_neg c3]
        refine ⟨true, rfl, ?_⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt, UInt32.lt_iff_toNat_lt,
          UInt64.lt_iff_toNat_lt, shr1, not_and, Nat.not_lt] at c3
        refine ⟨fun _ => ⟨c1', c2', fun h1 => c3 h1⟩, fun _ => rfl⟩
    · have c2' : Pn pos (Nd slots k.toNat) ≠ k.toNat := fun c => c2 (UInt32.toNat_inj.mp c)
      rw [if_pos (by rw [bne_iff_ne]; exact c2)]
      simp only [bind, Option.bind, pure]
      by_cases c3 : ((decide (k > (1 : UInt32))) && (decide ((slots.getD k.toNat (default : HeapSlot)).key < (slots.getD (k >>> (1 : UInt32)).toNat (default : HeapSlot)).key))) = true
      · rw [if_pos c3]
        exact ⟨false, rfl, ⟨fun h => (by cases h), fun h => absurd h.2.1 c2'⟩⟩
      · rw [if_neg c3]
        exact ⟨false, rfl, ⟨fun h => (by cases h), fun h => absurd h.2.1 c2'⟩⟩

theorem v1_loop (slots : Array HeapSlot) (pos : Array UInt32) {hooks : UInt32}
    (hh : hooks.toNat = pos.size) (n : UInt32) (hn : n.toNat + 1 < 4294967296) :
    ∀ (fuel : Nat) (ok : Bool) (k : UInt32), k.toNat ≤ n.toNat + 1 →
    n.toNat + 1 - k.toNat < fuel →
    ∃ ok' k', heap_validate.loop1 slots pos hooks n ok k fuel = some (ok', k') ∧
      (ok' = true ↔ ok = true ∧ ∀ j, k.toNat ≤ j → j ≤ n.toNat → SlotOk slots pos j) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ h; omega
  | succ fuel ih =>
    intro ok k hk hf
    rw [v1_eq]
    cases ok with
    | false =>
      rw [if_neg (by simp)]
      exact ⟨false, k, rfl, by simp⟩
    | true =>
      by_cases hle : k ≤ n
      · have hle' : k.toNat ≤ n.toNat := UInt32.le_iff_toNat_le.mp hle
        rw [if_pos (by simp only [Bool.true_and, decide_eq_true_eq]; exact hle)]
        obtain ⟨b, eb, hb⟩ := chk_spec slots pos hh k
        rw [eb]
        have e1 : (k + (1 : UInt32)).toNat = k.toNat + 1 := add1 _ (by omega)
        obtain ⟨ok', k', e, he⟩ := ih b (k + (1 : UInt32)) (by omega) (by omega)
        refine ⟨ok', k', e, ?_⟩
        rw [he, hb, e1]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨rfl, ?_⟩
          intro j hj hjn
          by_cases hjk : j = k.toNat
          · rw [hjk]; exact h1
          · exact h2 j (by omega) hjn
        · rintro ⟨_, h2⟩
          exact ⟨h2 _ (Nat.le_refl _) hle', fun j hj hjn => h2 j (by omega) hjn⟩
      · have hle' : ¬ k.toNat ≤ n.toNat := fun c => hle (UInt32.le_iff_toNat_le.mpr c)
        rw [if_neg (by simp only [Bool.true_and, decide_eq_true_eq]; exact hle)]
        refine ⟨true, k, rfl, ?_⟩
        constructor
        · intro _
          exact ⟨rfl, fun j hj hjn => by omega⟩
        · intro _; rfl

theorem v2_loop (pos : Array UInt32) {hooks : UInt32} (hh : hooks.toNat = pos.size)
    (hsz : pos.size < 4294967296) :
    ∀ (fuel : Nat) (cnt i : UInt32), i.toNat ≤ pos.size →
    cnt.toNat = (linked pos i.toNat).length → pos.size - i.toNat < fuel →
    ∃ c' i', heap_validate.loop2 pos hooks cnt i fuel = some (c', i') ∧
      c'.toNat = (linked pos pos.size).length := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ h; omega
  | succ fuel ih =>
    intro cnt i hi hc hf
    rw [heap_validate.loop2]
    by_cases hlt : i < hooks
    · rw [if_pos (decide_eq_true hlt)]
      have hlt' : i.toNat < pos.size := by rw [← hh]; exact UInt32.lt_iff_toNat_lt.mp hlt
      have e1 : (i + (1 : UInt32)).toNat = i.toNat + 1 := add1 _ (by omega)
      have hle := linked_le pos i.toNat
      by_cases hz : pos.getD i.toNat (0 : UInt32) = 0
      · have hz' : Pn pos i.toNat = 0 := (eq_zero_iff _).mp hz
        rw [if_neg (by rw [bne_iff_ne]; exact fun c => c hz)]
        simp only [bind, Option.bind, pure]
        exact ih cnt (i + (1 : UInt32)) (by omega)
          (by rw [e1, linked_succ, hc]; simp [hz']) (by omega)
      · have hz' : Pn pos i.toNat ≠ 0 := fun c => hz ((eq_zero_iff _).mpr c)
        rw [if_pos (by rw [bne_iff_ne]; exact hz)]
        simp only [bind, Option.bind, pure]
        exact ih (cnt + (1 : UInt32)) (i + (1 : UInt32)) (by omega)
          (by rw [e1, linked_succ, add1 _ (by omega), hc]; simp [hz']) (by omega)
    · rw [if_neg (fun c => hlt (of_decide_eq_true c))]
      have hlt' : ¬ i.toNat < pos.size := by
        rw [← hh]; exact fun c => hlt (UInt32.lt_iff_toNat_lt.mpr c)
      have : i.toNat = pos.size := by omega
      exact ⟨cnt, i, rfl, by rw [hc, this]⟩

/-- `heap_validate` decides the invariant: for every heap array and hook
array whose sizes fit `u32`, it returns, changes neither array, and
answers `true` exactly when `Heap` holds. -/
theorem heap_validate_decides {slots : Array HeapSlot} {pos : Array UInt32}
    (hs : slots.size < 4294967296) (hp : pos.size < 4294967296) {fuel : Nat}
    (hf : slots.size + pos.size < fuel) :
    ∃ b, heap_validate slots pos fuel = some (b, slots, pos) ∧ (b = true ↔ Heap slots pos) := by
  have hcap : slots.size.toUInt32.toNat = slots.size := by
    simp [Nat.toUInt32]; omega
  have hh : pos.size.toUInt32.toNat = pos.size := by
    simp [Nat.toUInt32]; omega
  unfold heap_validate
  dsimp only
  by_cases h0 : slots.size.toUInt32 = 0
  · rw [if_pos (by rw [beq_iff_eq]; exact h0)]
    have : slots.size = 0 := by rw [← hcap]; exact (eq_zero_iff _).mp h0
    refine ⟨false, rfl, ?_⟩
    constructor
    · intro h; cases h
    · intro h; have := h.cap; omega
  · rw [if_neg (by rw [beq_iff_eq]; exact h0)]
    obtain ⟨c', i', e2, hc⟩ := v2_loop pos hh hp fuel (0 : UInt32) (0 : UInt32) (Nat.zero_le _)
      (by simp [linked]) (by show pos.size - 0 < fuel; omega)
    have hcnt : c' = (slots.getD 0 (default : HeapSlot)).node ↔
        (linked pos pos.size).length = size slots := by
      rw [← hc, ← UInt32.toNat_inj]; rfl
    by_cases hn : (slots.getD 0 (default : HeapSlot)).node < slots.size.toUInt32
    · have hn' : size slots < slots.size := by
        rw [← hcap]; exact UInt32.lt_iff_toNat_lt.mp hn
      obtain ⟨ok', k', e1, hok⟩ := v1_loop slots pos hh (slots.getD 0 (default : HeapSlot)).node
        (by show size slots + 1 < _; omega) fuel (decide ((slots.getD 0 (default : HeapSlot)).node
          < slots.size.toUInt32)) (1 : UInt32)
        (by show 1 ≤ size slots + 1; omega) (by show size slots + 1 - 1 < fuel; omega)
      have one : (1 : UInt32).toNat = 1 := rfl
      have hsz' : (slots.getD 0 (default : HeapSlot)).node.toNat = size slots := rfl
      simp only [one, hsz'] at hok
      simp only [e1, e2, bind, Option.bind, pure]
      refine ⟨_, rfl, ?_⟩
      rw [Bool.and_eq_true, beq_iff_eq, hok, hcnt]
      simp only [decide_eq_true_eq]
      constructor
      · rintro ⟨⟨_, hsl⟩, hlen⟩
        refine ⟨hn', links_iff_count.mpr ⟨fun k k1 kn => (hsl k k1 kn).2.1, hlen⟩, ?_⟩
        intro k kn klo
        exact (hsl k (by omega) kn).2.2 (by omega)
      · intro h
        have lc := links_iff_count.mp h.links
        refine ⟨⟨hn, ?_⟩, lc.2⟩
        intro j j1 jn
        have sj := lc.1 j j1 jn
        exact ⟨Pn_lt (by omega), sj, fun hj => h.ord j jn (by omega)⟩
    · have hn' : ¬ size slots < slots.size := by
        rw [← hcap]; exact fun c => hn (UInt32.lt_iff_toNat_lt.mpr c)
      have hfalse : decide ((slots.getD 0 (default : HeapSlot)).node < slots.size.toUInt32)
          = false := decide_eq_false hn
      rw [hfalse]
      have hfuel : fuel = (fuel - 1) + 1 := by omega
      have e1 : heap_validate.loop1 slots pos pos.size.toUInt32
          (slots.getD 0 (default : HeapSlot)).node false (1 : UInt32) fuel
          = some (false, (1 : UInt32)) := by
        rw [hfuel, v1_eq, if_neg (by simp)]
      simp only [e1, e2, bind, Option.bind, pure]
      refine ⟨_, rfl, ?_⟩
      constructor
      · intro h; simp at h
      · intro h; exact absurd h.cap hn'

/-! ## The multiset of entries -/

/-- The occupied slots in slot order. Up to permutation this is the
multiset of (key, element) pairs of the heap. -/
def entries (slots : Array HeapSlot) : List HeapSlot :=
  (List.range' 1 (size slots)).map (fun k => slots.getD k default)

theorem Heap.mem_entries {slots : Array HeapSlot} {pos : Array UInt32} (h : Heap slots pos)
    (s : HeapSlot) : s ∈ entries slots ↔ val slots pos s.node.toNat = some s.key := by
  simp only [entries, List.mem_map, List.mem_range'_1]
  constructor
  · rintro ⟨k, ⟨k1, kn⟩, rfl⟩
    exact h.val_slot k1 (by omega)
  · intro hv
    obtain ⟨h0, hn, hnd, hk⟩ := h.val_some hv
    refine ⟨Pn pos s.node.toNat, ⟨by omega, by omega⟩, ?_⟩
    have e1 : (slots.getD (Pn pos s.node.toNat) default).key = s.key := hk
    have e2 : (slots.getD (Pn pos s.node.toNat) default).node = s.node := UInt32.toNat_inj.mp hnd
    generalize slots.getD (Pn pos s.node.toNat) default = t at e1 e2
    cases t; cases s
    simp only at e1 e2
    rw [e1, e2]

theorem Heap.nodup_entries {slots : Array HeapSlot} {pos : Array UInt32} (h : Heap slots pos) :
    (entries slots).Nodup := by
  unfold entries
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  refine List.Pairwise.imp_of_mem ?_ (List.nodup_range' (s := 1) (n := size slots) 1)
  intro a b ha hb hab e
  rw [List.mem_range'_1] at ha hb
  have h1 := h.links.slot a ha.1 (by omega)
  have h2 := h.links.slot b hb.1 (by omega)
  have : Nd slots a = Nd slots b := congrArg (fun t => t.node.toNat) e
  rw [this] at h1
  omega

/-- The entries of the elements other than `i`. -/
def rest (slots : Array HeapSlot) (i : UInt32) : List HeapSlot :=
  (entries slots).filter (fun s => decide (s.node ≠ i))

theorem mem_rest {slots : Array HeapSlot} {i : UInt32} {s : HeapSlot} :
    s ∈ rest slots i ↔ s ∈ entries slots ∧ s.node ≠ i := by
  simp [rest]

theorem Heap.nodup_rest {slots : Array HeapSlot} {pos : Array UInt32} (h : Heap slots pos)
    (i : UInt32) : (rest slots i).Nodup :=
  List.Pairwise.filter _ h.nodup_entries

/-- The entries are the entry of `i` and the rest. -/
theorem Heap.entries_split {slots : Array HeapSlot} {pos : Array UInt32} (h : Heap slots pos)
    {i : UInt32} {k : UInt64} (hin : val slots pos i.toNat = some k) :
    (entries slots).Perm (({ key := k, node := i } : HeapSlot) :: rest slots i) := by
  have hnot : ({ key := k, node := i } : HeapSlot) ∉ rest slots i := by
    intro c; exact (mem_rest.mp c).2 rfl
  rw [List.perm_ext_iff_of_nodup h.nodup_entries (List.nodup_cons.mpr ⟨hnot, h.nodup_rest i⟩)]
  intro s
  rw [List.mem_cons, mem_rest]
  constructor
  · intro hs
    by_cases hi : s.node = i
    · left
      have := (h.mem_entries s).mp hs
      rw [hi, hin] at this
      cases s
      simp only [Option.some.injEq] at this hi
      rw [this, hi]
    · exact Or.inr ⟨hs, hi⟩
  · rintro (e | e)
    · rw [e]; exact (h.mem_entries _).mpr hin
    · exact e.1

theorem Heap.rest_of_none {slots : Array HeapSlot} {pos : Array UInt32} (h : Heap slots pos)
    {i : UInt32} (hout : val slots pos i.toNat = none) : rest slots i = entries slots := by
  unfold rest
  rw [List.filter_eq_self]
  intro s hs
  have := (h.mem_entries s).mp hs
  simp only [decide_eq_true_eq]
  intro e
  rw [e, hout] at this
  cases this

theorem rest_perm {a b : Array HeapSlot} {pa pb : Array UInt32} (ha : Heap a pa)
    (hb : Heap b pb) {i : UInt32} (hv : ∀ j, j ≠ i.toNat → val b pb j = val a pa j) :
    (rest b i).Perm (rest a i) := by
  rw [List.perm_ext_iff_of_nodup (hb.nodup_rest i) (ha.nodup_rest i)]
  intro s
  rw [mem_rest, mem_rest, hb.mem_entries, ha.mem_entries]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [← hv _ (fun c => h2 (UInt32.toNat_inj.mp c))]; exact h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [hv _ (fun c => h2 (UInt32.toNat_inj.mp c))]; exact h1, h2⟩

/-- An element gained: the entries gain its entry. -/
theorem entries_insert {a b : Array HeapSlot} {pa pb : Array UInt32} (ha : Heap a pa)
    (hb : Heap b pb) {i : UInt32} {key : UInt64}
    (hv : ∀ j, val b pb j = if j = i.toNat then some key else val a pa j)
    (hout : val a pa i.toNat = none) :
    (entries b).Perm (({ key := key, node := i } : HeapSlot) :: entries a) := by
  have h1 := hb.entries_split (i := i) (k := key) (by rw [hv]; simp)
  have h2 := rest_perm ha hb (i := i) (fun j hj => by rw [hv]; simp [hj])
  rw [ha.rest_of_none hout] at h2
  exact h1.trans (List.Perm.cons _ h2)

/-- An element lost: the entries lose its entry. -/
theorem entries_remove {a b : Array HeapSlot} {pa pb : Array UInt32} (ha : Heap a pa)
    (hb : Heap b pb) {i : UInt32} {k : UInt64}
    (hv : ∀ j, val b pb j = if j = i.toNat then none else val a pa j)
    (hin : val a pa i.toNat = some k) :
    (entries a).Perm (({ key := k, node := i } : HeapSlot) :: entries b) := by
  have h1 := ha.entries_split hin
  have h2 := rest_perm ha hb (i := i) (fun j hj => by rw [hv]; simp [hj])
  rw [hb.rest_of_none (by rw [hv]; simp)] at h2
  exact h1.trans (List.Perm.cons _ h2.symm)

/-- An element re-keyed: its entry is exchanged. -/
theorem entries_rekey {a b : Array HeapSlot} {pa pb : Array UInt32} (ha : Heap a pa)
    (hb : Heap b pb) {i : UInt32} {key old : UInt64}
    (hv : ∀ j, val b pb j = if j = i.toNat then some key else val a pa j)
    (hin : val a pa i.toNat = some old) :
    (entries a).Perm (({ key := old, node := i } : HeapSlot) :: rest a i) ∧
      (entries b).Perm (({ key := key, node := i } : HeapSlot) :: rest a i) := by
  refine ⟨ha.entries_split hin, ?_⟩
  have h1 := hb.entries_split (i := i) (k := key) (by rw [hv]; simp)
  have h2 := rest_perm ha hb (i := i) (fun j hj => by rw [hv]; simp [hj])
  exact h1.trans (List.Perm.cons _ h2)

/-! ## The operations as multiset operations -/

/-- `heap_push` adds the entry `(key, i)` to the multiset. -/
theorem heap_push_perm {slots : Array HeapSlot} {pos : Array UInt32} {i : UInt32} {key : UInt64}
    {fuel : Nat} (h : Heap slots pos) (hout : Pn pos i.toNat = 0) (hi : i.toNat < pos.size)
    (hroom : size slots + 1 < slots.size) (hsz : slots.size ≤ 4294967296) (hf : 32 ≤ fuel) :
    ∃ slots' pos', heap_push slots pos i key fuel = some ((), slots', pos') ∧
      Heap slots' pos' ∧
      (entries slots').Perm (({ key := key, node := i } : HeapSlot) :: entries slots) := by
  obtain ⟨s', p', e, hp, _, _, _, hv⟩ := heap_push_spec (key := key) h hout hi hroom hsz hf
  exact ⟨s', p', e, hp, entries_insert h hp hv (by simp [val, view, hout])⟩

/-- `heap_pop` on a nonempty heap removes an entry with a least key and
returns its element. -/
theorem heap_pop_perm {slots : Array HeapSlot} {pos : Array UInt32} {fuel : Nat}
    (h : Heap slots pos) (hne : size slots ≠ 0) (hf : 32 ≤ fuel) :
    ∃ (top : UInt32) (k : UInt64) (slots' : Array HeapSlot) (pos' : Array UInt32),
      heap_pop slots pos fuel = some (top, slots', pos') ∧ Heap slots' pos' ∧
      (entries slots).Perm (({ key := k, node := top } : HeapSlot) :: entries slots') ∧
      ∀ s ∈ entries slots, k ≤ s.key := by
  obtain ⟨s', p', e, hp, _, _, _, vtop, hmin, hv⟩ := heap_pop_spec h hne hf
  refine ⟨_, K slots 1, s', p', e, hp, entries_remove h hp hv vtop, ?_⟩
  intro s hs
  exact hmin _ _ ((h.mem_entries s).mp hs)

/-- `heap_erase` removes the entry of the element. -/
theorem heap_erase_perm {slots : Array HeapSlot} {pos : Array UInt32} {i : UInt32} {k : UInt64}
    {fuel : Nat} (h : Heap slots pos) (hin : val slots pos i.toNat = some k) (hf : 32 ≤ fuel) :
    ∃ slots' pos', heap_erase slots pos i fuel = some ((), slots', pos') ∧
      Heap slots' pos' ∧
      (entries slots).Perm (({ key := k, node := i } : HeapSlot) :: entries slots') := by
  obtain ⟨s', p', e, hp, _, _, _, hv⟩ := heap_erase_spec h (h.val_some hin).1 hf
  exact ⟨s', p', e, hp, entries_remove h hp hv hin⟩

/-- `heap_update` exchanges the entry of the element for `(key, i)`. -/
theorem heap_update_perm {slots : Array HeapSlot} {pos : Array UInt32} {i : UInt32}
    {key old : UInt64} {fuel : Nat} (h : Heap slots pos)
    (hin : val slots pos i.toNat = some old) (hf : 32 ≤ fuel) :
    ∃ slots' pos', heap_update slots pos i key fuel = some ((), slots', pos') ∧
      Heap slots' pos' ∧
      (entries slots).Perm (({ key := old, node := i } : HeapSlot) :: rest slots i) ∧
      (entries slots').Perm (({ key := key, node := i } : HeapSlot) :: rest slots i) := by
  obtain ⟨s', p', e, hp, _, _, _, hv⟩ := heap_update_spec (key := key) h (h.val_some hin).1 hf
  exact ⟨s', p', e, hp, entries_rekey h hp hv hin⟩

/-- `heap_decrease_key` to a key that is not larger exchanges the entry of
the element for `(key, i)`. -/
theorem heap_decrease_key_perm {slots : Array HeapSlot} {pos : Array UInt32} {i : UInt32}
    {key old : UInt64} {fuel : Nat} (h : Heap slots pos)
    (hin : val slots pos i.toNat = some old) (hle : key ≤ old) (hf : 32 ≤ fuel) :
    ∃ slots' pos', heap_decrease_key slots pos i key fuel = some ((), slots', pos') ∧
      Heap slots' pos' ∧
      (entries slots).Perm (({ key := old, node := i } : HeapSlot) :: rest slots i) ∧
      (entries slots').Perm (({ key := key, node := i } : HeapSlot) :: rest slots i) := by
  obtain ⟨s', p', e, hp, _, _, _, hv⟩ := heap_decrease_key_spec h hin hle hf
  exact ⟨s', p', e, hp, entries_rekey h hp hv hin⟩

end Oak.Stdlib.Intrusive.Heap
