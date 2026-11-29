import Std.Tactic.BVDecide
import Oak.Stdlib.CrdtExtracted
import Oak.Stdlib.CrdtLattice
import Oak.Stdlib.CrdtCounterLaws
import Oak.Stdlib.CrdtSetLaws
import Oak.Stdlib.CrdtDotsLaws

/-!
# Oak.Stdlib.CrdtMergeRefinement — the sorted merges refine their models

The G-Set, the LWW-Element-Set and the dot store of the `crdt` package
(`stdlib/crdt.oak`, `stdlib/crdt_dots.oak`) merge with two-pointer loops
over sorted spans. `CrdtSetLaws.lean` and `CrdtDotsLaws.lean` prove the
lattice laws of hand-written models; this file proves that the *extracted*
loops (`CrdtExtracted.lean`) compute those models' joins, for every input,
by induction over the fuel of each loop — no bounded instance is evaluated.

Each merge is treated in three steps.

1. **The loops compute a list function.** `gset_merge_spec`,
   `lwwset_merge_spec` and `dots_merge_spec` say what the extracted merge
   returns, as an equation: `Ok` with the result stored at the front of the
   destination exactly when it fits, `Err(.Full)` with the destination
   untouched otherwise. The list functions (`gsetUnion`, `lwwUnion`,
   `dotsJoin`, `compactL`, `dotsJoinState`) follow the loops step for step.
   Hypotheses: every span length is below `2 ^ 32` (a span length is a
   `u32`), the fuel exceeds the source lengths, and for the dot store the
   three vectors have one length and the two source clouds are strictly
   increasing (the context lookup is a binary search).
2. **The list function is the model's join.** `gsetUnion_refines`
   (`setLattice`), `lwwUnion_refines` (`lwwSetLattice`),
   `dotsJoinState_refines` (`DotStore.join`), through the abstractions
   `gsetOf`, `lwwOf`, `dotsOf`; and the join of valid layouts is valid
   (`gsetUnion_valid`, `lwwUnion_valid`, `dotsJoinState_valid`).
3. **Valid layouts are canonical** (`gsetOf_inj`, `lwwOf_inj`,
   `dotsOf_inj`, from `Sorted.ext`): equal abstract states are equal words.
   So the model's lattice laws transfer to the layouts: the extracted merges
   are commutative, associative and idempotent on valid states
   (`gset_merge_comm`/`_assoc`/`_idem`, `lwwset_merge_comm`/`_assoc`/`_idem`,
   `dots_merge_comm`/`_assoc`/`_idem`), and `gsetMergeLattice`,
   `lwwMergeLattice`, `dotsMergeLattice` package the computed functions as
   `Semilattice`s on valid states, to which `Semilattice.converges` (strong
   eventual consistency) applies.

`gset_merge_refines`, `lwwset_merge_refines` and `dots_merge_refines` are
the combined statements: valid sources and enough capacity give `Ok`, a
valid result, and the model's join.

Validity is stated here as propositions (`GSetValid`, `LwwValid`,
`DotsValid`) that say what `gset_valid`, `lwwset_valid` and `dots_valid`
check; `CrdtMutatorRefinement.lean` proves that the extracted checkers
decide them. `DotsValid` leaves out the one clause of `dots_valid` no law
needs (every entry's dot is in the context); that file adds it. The four packing facts about dots are
closed by `bv_decide`.
-/

namespace Oak.Stdlib.Crdt.MergeRefinement

/-! ## Writing a list into an array -/

/-- `l` with the elements from position `k` on overwritten by `L`. -/
def spliceL {α : Type} (l : List α) (k : Nat) (L : List α) : List α :=
  l.take k ++ (L ++ l.drop (k + L.length))

/-- The array `dst` with `L` stored from position `k` on: what a loop that
stores the elements of `L` one after another leaves. -/
def splice {α : Type} (dst : Array α) (k : Nat) (L : List α) : Array α :=
  (spliceL dst.toList k L).toArray

theorem spliceL_nil {α : Type} (l : List α) (k : Nat) : spliceL l k [] = l := by
  simp [spliceL]

theorem spliceL_cons {α : Type} (x : α) (L : List α) : ∀ (l : List α) (k : Nat), k < l.length →
    spliceL (l.set k x) (k + 1) L = spliceL l k (x :: L) := by
  intro l
  induction l with
  | nil => intro k hk; simp at hk
  | cons y l ih =>
    intro k hk
    cases k with
    | zero =>
      simp only [spliceL, List.set_cons_zero, List.take_succ_cons, List.take_zero, List.length_cons]
      have h1 : 0 + 1 + L.length = L.length + 1 := by omega
      have h2 : 0 + (L.length + 1) = L.length + 1 := by omega
      rw [h1, h2]
      simp
    | succ k =>
      have hk' : k < l.length := by simpa using hk
      have := ih k hk'
      simp only [spliceL, List.length_cons] at this ⊢
      have h1 : k + 1 + 1 + L.length = (k + 1 + L.length) + 1 := by omega
      have h2 : k + 1 + (L.length + 1) = (k + (L.length + 1)) + 1 := by omega
      rw [h1, h2]
      simp only [List.set_cons_succ, List.take_succ_cons, List.drop_succ_cons, List.cons_append]
      rw [this]
      simp

theorem spliceL_length {α : Type} (l : List α) (k : Nat) (L : List α) (h : k + L.length ≤ l.length) :
    (spliceL l k L).length = l.length := by
  simp only [spliceL, List.length_append, List.length_take, List.length_drop]
  omega

theorem spliceL_append {α : Type} (l : List α) (k : Nat) (P Q : List α)
    (h : k + P.length ≤ l.length) :
    spliceL (spliceL l k P) (k + P.length) Q = spliceL l k (P ++ Q) := by
  have hk : (l.take k).length = k := by rw [List.length_take]; omega
  have e1 : spliceL l k P = (l.take k ++ P) ++ l.drop (k + P.length) := by
    simp [spliceL]
  have hlen : (l.take k ++ P).length = k + P.length := by rw [List.length_append, hk]
  unfold spliceL
  rw [show l.take k ++ (P ++ l.drop (k + P.length)) = (l.take k ++ P) ++ l.drop (k + P.length) by simp]
  rw [List.take_left' hlen]
  have hgen : ∀ (A B : List α) (n : Nat), A.length = n →
      List.drop (n + Q.length) (A ++ B) = List.drop Q.length B := by
    intro A B n hn
    subst hn
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), Nat.add_sub_cancel_left]
    simp
  have hd : List.drop (k + P.length + Q.length) ((l.take k ++ P) ++ l.drop (k + P.length))
      = l.drop (k + (P ++ Q).length) := by
    rw [hgen _ _ _ hlen, List.drop_drop, List.length_append]
    congr 1; omega
  rw [hd]
  simp

theorem splice_nil {α : Type} (dst : Array α) (k : Nat) : splice dst k [] = dst := by
  simp [splice, spliceL_nil]

theorem splice_cons {α : Type} (dst : Array α) (k : Nat) (x : α) (L : List α) (h : k < dst.size) :
    splice (dst.setIfInBounds k x) (k + 1) L = splice dst k (x :: L) := by
  unfold splice
  rw [Array.toList_setIfInBounds, spliceL_cons x L dst.toList k (by simpa using h)]

theorem splice_size {α : Type} (dst : Array α) (k : Nat) (L : List α) (h : k + L.length ≤ dst.size) :
    (splice dst k L).size = dst.size := by
  unfold splice
  rw [List.size_toArray, spliceL_length _ _ _ (by simpa using h)]
  simp

theorem splice_append {α : Type} (dst : Array α) (k : Nat) (P Q : List α)
    (h : k + P.length ≤ dst.size) :
    splice (splice dst k P) (k + P.length) Q = splice dst k (P ++ Q) := by
  unfold splice
  rw [spliceL_append _ _ _ _ (by simpa using h)]

/-- The stored list is the prefix of the result. -/
theorem splice_take {α : Type} (dst : Array α) (L : List α) :
    (splice dst 0 L).toList.take L.length = L := by
  simp [splice, spliceL]

/-- Past the stored list the destination is as it was. -/
theorem splice_drop {α : Type} (dst : Array α) (L : List α) :
    (splice dst 0 L).toList.drop L.length = dst.toList.drop L.length := by
  simp [splice, spliceL]

/-! ## Index facts -/

theorem lt_size_iff {α : Type} (xs : Array α) (h : xs.size < 2 ^ 32) (i : UInt32) :
    i < xs.size.toUInt32 ↔ i.toNat < xs.size := by
  rw [UInt32.lt_iff_toNat_lt, size_toUInt32 xs h]

theorem toNat_succ (i : UInt32) (h : i.toNat + 1 < 2 ^ 32) : (i + 1).toNat = i.toNat + 1 := by
  rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 by decide]
  exact Nat.mod_eq_of_lt h

theorem drop_cons_getD {α : Type} (xs : Array α) (i : Nat) (d : α) (h : i < xs.size) :
    xs.toList.drop i = xs.getD i d :: xs.toList.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa using h)]
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h]

theorem drop_size {α : Type} (xs : Array α) (i : Nat) (h : xs.size ≤ i) : xs.toList.drop i = [] := by
  apply List.drop_eq_nil_of_le; simpa using h

/-! ## G-Set: the two-pointer union -/

/-- The union of two sorted lists as the loops of `gset_union_into` compute
it: the smaller head first, one copy of a head both lists share. -/
def gsetUnion : List UInt64 → List UInt64 → List UInt64
  | [], lb => lb
  | x :: la, [] => x :: la
  | x :: la, y :: lb =>
    if x < y then x :: gsetUnion la (y :: lb)
    else if y < x then y :: gsetUnion (x :: la) lb
    else x :: gsetUnion la lb
termination_by la lb => la.length + lb.length

theorem gsetUnion_nil_right (la : List UInt64) : gsetUnion la [] = la := by
  cases la <;> simp [gsetUnion]

theorem gsetUnion_length_le (la lb : List UInt64) :
    (gsetUnion la lb).length ≤ la.length + lb.length := by
  fun_induction gsetUnion la lb <;> simp_all <;> omega

/-- The first loop of `gset_union_into`: it runs until one side is used up,
and what it has stored followed by the two remainders is the union. -/
theorem gset_union_loop1 (a b : Array UInt64) (ha : a.size < 2 ^ 32) (hb : b.size < 2 ^ 32)
    (fuel : Nat) : ∀ (dst : Array UInt64) (i j k : UInt32),
    i.toNat ≤ a.size → j.toNat ≤ b.size → dst.size < 2 ^ 32 →
    k.toNat + (gsetUnion (a.toList.drop i.toNat) (b.toList.drop j.toNat)).length ≤ dst.size →
    (a.size - i.toNat) + (b.size - j.toNat) < fuel →
    ∃ dst' i' j' k', gset_union_into.loop1 dst a b i j k fuel = some (dst', i', j', k') ∧
      i'.toNat ≤ a.size ∧ j'.toNat ≤ b.size ∧ (i'.toNat = a.size ∨ j'.toNat = b.size) ∧
      dst'.size = dst.size ∧
      k'.toNat + (a.size - i'.toNat) + (b.size - j'.toNat) =
        k.toNat + (gsetUnion (a.toList.drop i.toNat) (b.toList.drop j.toNat)).length ∧
      splice dst' k'.toNat (a.toList.drop i'.toNat ++ b.toList.drop j'.toNat) =
        splice dst k.toNat (gsetUnion (a.toList.drop i.toNat) (b.toList.drop j.toNat)) := by
  induction fuel with
  | zero => intro dst i j k _ _ _ _ hf; omega
  | succ fuel ih =>
    intro dst i j k hi hj hd hcap hf
    unfold gset_union_into.loop1
    by_cases hc : i.toNat < a.size ∧ j.toNat < b.size
    · obtain ⟨hia, hjb⟩ := hc
      have hc1 : decide (i < a.size.toUInt32) = true := decide_eq_true ((lt_size_iff a ha i).mpr hia)
      have hc2 : decide (j < b.size.toUInt32) = true := decide_eq_true ((lt_size_iff b hb j).mpr hjb)
      simp only [hc1, hc2, Bool.and_self, ↓reduceIte]
      have ea := drop_cons_getD a i.toNat 0 hia
      have eb := drop_cons_getD b j.toNat 0 hjb
      have hi1 := toNat_succ i (by omega)
      have hj1 := toNat_succ j (by omega)
      -- One step: `w` is stored, the pointers move to `i2` and `j2`.
      have key : ∀ (w : UInt64) (i2 j2 : UInt32), i2.toNat ≤ a.size → j2.toNat ≤ b.size →
          gsetUnion (a.toList.drop i.toNat) (b.toList.drop j.toNat) =
            w :: gsetUnion (a.toList.drop i2.toNat) (b.toList.drop j2.toNat) →
          (a.size - i2.toNat) + (b.size - j2.toNat) < fuel →
          ∃ dst' i' j' k', gset_union_into.loop1 (dst.setIfInBounds k.toNat w) a b i2 j2 (k + 1) fuel =
              some (dst', i', j', k') ∧
            i'.toNat ≤ a.size ∧ j'.toNat ≤ b.size ∧ (i'.toNat = a.size ∨ j'.toNat = b.size) ∧
            dst'.size = dst.size ∧
            k'.toNat + (a.size - i'.toNat) + (b.size - j'.toNat) =
              k.toNat + (gsetUnion (a.toList.drop i.toNat) (b.toList.drop j.toNat)).length ∧
            splice dst' k'.toNat (a.toList.drop i'.toNat ++ b.toList.drop j'.toNat) =
              splice dst k.toNat (gsetUnion (a.toList.drop i.toNat) (b.toList.drop j.toNat)) := by
        intro w i2 j2 hi2 hj2 hu hm
        rw [hu] at hcap ⊢
        simp only [List.length_cons] at hcap ⊢
        have hk1 := toNat_succ k (by omega)
        obtain ⟨dst', i', j', k', heq, h1, h2, h3, h4, h5, h6⟩ :=
          ih (dst.setIfInBounds k.toNat w) i2 j2 (k + 1) hi2 hj2
            (by rw [Array.size_setIfInBounds]; exact hd)
            (by rw [Array.size_setIfInBounds, hk1]; omega) hm
        rw [hk1] at h5 h6
        rw [Array.size_setIfInBounds] at h4
        refine ⟨dst', i', j', k', heq, h1, h2, h3, h4, by omega, ?_⟩
        rw [h6, splice_cons dst k.toNat w _ (by omega)]
      have hcc := gsetUnion.eq_3 (a.getD i.toNat 0) (a.toList.drop (i.toNat + 1))
        (b.getD j.toNat 0) (b.toList.drop (j.toNat + 1))
      rw [← ea, ← eb] at hcc
      by_cases hxy : a.getD i.toNat 0 < b.getD j.toNat 0
      · have h1 : decide (a.getD i.toNat 0 < b.getD j.toNat 0) = true := decide_eq_true hxy
        have h2 : decide (a.getD i.toNat 0 ≤ b.getD j.toNat 0) = true :=
          decide_eq_true (UInt64.le_of_lt hxy)
        have h3 : decide (b.getD j.toNat 0 ≤ a.getD i.toNat 0) = false :=
          decide_eq_false (UInt64.not_le.mpr hxy)
        simp only [h1, h2, h3, ↓reduceIte, Bool.false_eq_true, UInt32.add_zero]
        refine key _ (i + 1) j (by omega) hj ?_ (by omega)
        rw [hcc, if_pos hxy, hi1]
      · by_cases hyx : b.getD j.toNat 0 < a.getD i.toNat 0
        · have h1 : decide (a.getD i.toNat 0 < b.getD j.toNat 0) = false := decide_eq_false hxy
          have h2 : decide (a.getD i.toNat 0 ≤ b.getD j.toNat 0) = false :=
            decide_eq_false (UInt64.not_le.mpr hyx)
          have h3 : decide (b.getD j.toNat 0 ≤ a.getD i.toNat 0) = true :=
            decide_eq_true (UInt64.le_of_lt hyx)
          simp only [h1, h2, h3, ↓reduceIte, Bool.false_eq_true, UInt32.add_zero]
          refine key _ i (j + 1) hi (by omega) ?_ (by omega)
          rw [hcc, if_neg hxy, if_pos hyx, hj1]
        · have hxe : a.getD i.toNat 0 = b.getD j.toNat 0 :=
            UInt64.le_antisymm (UInt64.not_lt.mp hyx) (UInt64.not_lt.mp hxy)
          have h1 : decide (a.getD i.toNat 0 < b.getD j.toNat 0) = false := decide_eq_false hxy
          have h2 : decide (a.getD i.toNat 0 ≤ b.getD j.toNat 0) = true :=
            decide_eq_true (UInt64.not_lt.mp hyx)
          have h3 : decide (b.getD j.toNat 0 ≤ a.getD i.toNat 0) = true :=
            decide_eq_true (UInt64.not_lt.mp hxy)
          simp only [h1, h2, h3, ↓reduceIte, Bool.false_eq_true]
          refine key _ (i + 1) (j + 1) (by omega) (by omega) ?_ (by omega)
          rw [hcc, if_neg hxy, if_neg hyx, hi1, hj1, hxe]
    · have hc' : (decide (i < a.size.toUInt32) && decide (j < b.size.toUInt32)) = false := by
        rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not,
          lt_size_iff a ha, lt_size_iff b hb]
        omega
      simp only [hc', Bool.false_eq_true, ↓reduceIte]
      refine ⟨dst, i, j, k, rfl, hi, hj, by omega, rfl, ?_, ?_⟩
      · by_cases hia : i.toNat = a.size
        · rw [drop_size a i.toNat (by omega)]
          simp [gsetUnion]; omega
        · rw [drop_size b j.toNat (by omega), gsetUnion_nil_right]
          simp; omega
      · by_cases hia : i.toNat = a.size
        · rw [drop_size a i.toNat (by omega)]
          simp [gsetUnion]
        · rw [drop_size b j.toNat (by omega), gsetUnion_nil_right]
          simp

/-- The second loop of `gset_union_into` stores what is left of `a`. -/
theorem gset_union_loop2 (a : Array UInt64) (ha : a.size < 2 ^ 32) (fuel : Nat) :
    ∀ (dst : Array UInt64) (i k : UInt32),
    i.toNat ≤ a.size → dst.size < 2 ^ 32 → k.toNat + (a.size - i.toNat) ≤ dst.size →
    a.size - i.toNat < fuel →
    ∃ i' k', gset_union_into.loop2 dst a i k fuel =
        some (splice dst k.toNat (a.toList.drop i.toNat), i', k') ∧
      k'.toNat = k.toNat + (a.size - i.toNat) := by
  induction fuel with
  | zero => intro dst i k _ _ _ hf; omega
  | succ fuel ih =>
    intro dst i k hi hd hcap hf
    unfold gset_union_into.loop2
    by_cases hia : i.toNat < a.size
    · have hc1 : decide (i < a.size.toUInt32) = true := decide_eq_true ((lt_size_iff a ha i).mpr hia)
      simp only [hc1, ↓reduceIte]
      have hi1 := toNat_succ i (by omega)
      have hk1 := toNat_succ k (by omega)
      obtain ⟨i', k', heq, hk'⟩ := ih (dst.setIfInBounds k.toNat (a.getD i.toNat 0)) (i + 1) (k + 1)
        (by omega) (by rw [Array.size_setIfInBounds]; exact hd)
        (by rw [Array.size_setIfInBounds, hk1, hi1]; omega) (by omega)
      rw [hk1, hi1, splice_cons dst k.toNat _ _ (by omega), ← drop_cons_getD a i.toNat 0 hia] at heq
      exact ⟨i', k', heq, by rw [hk', hk1, hi1]; omega⟩
    · have hc1 : decide (i < a.size.toUInt32) = false :=
        decide_eq_false (fun h => hia ((lt_size_iff a ha i).mp h))
      simp only [hc1, Bool.false_eq_true, ↓reduceIte]
      refine ⟨i, k, ?_, by omega⟩
      rw [drop_size a i.toNat (by omega), splice_nil]
      rfl

/-- The third loop is the second, on the other source. -/
theorem gset_union_loop3_eq (fuel : Nat) : ∀ (dst b : Array UInt64) (j k : UInt32),
    gset_union_into.loop3 dst b j k fuel = gset_union_into.loop2 dst b j k fuel := by
  induction fuel with
  | zero => intro dst b j k; rfl
  | succ fuel ih =>
    intro dst b j k
    unfold gset_union_into.loop3 gset_union_into.loop2
    simp only [ih]

/-- **`gset_union_into` stores the two-pointer union** and returns its
length, when the union fits. -/
theorem gset_union_into_spec (dst a b : Array UInt64) (hd : dst.size < 2 ^ 32)
    (ha : a.size < 2 ^ 32) (hb : b.size < 2 ^ 32)
    (hcap : (gsetUnion a.toList b.toList).length ≤ dst.size)
    (fuel : Nat) (hf : a.size + b.size < fuel) :
    gset_union_into dst a b fuel =
      some ((gsetUnion a.toList b.toList).length.toUInt32, splice dst 0 (gsetUnion a.toList b.toList)) := by
  obtain ⟨d1, i1, j1, k1, e1, hi1, hj1, hor, hs1, hk1, hsp1⟩ :=
    gset_union_loop1 a b ha hb fuel dst 0 0 0 (by simp) (by simp) hd (by simpa using hcap)
      (by simp; omega)
  simp only [UInt32.toNat_zero, List.drop_zero, Nat.zero_add] at hk1 hsp1
  obtain ⟨i2, k2, e2, hk2⟩ := gset_union_loop2 a ha fuel d1 i1 k1 hi1 (by omega) (by omega) (by omega)
  have hs2 : (splice d1 k1.toNat (a.toList.drop i1.toNat)).size = d1.size :=
    splice_size _ _ _ (by simp; omega)
  have hlen_a : (a.toList.drop i1.toNat).length = a.size - i1.toNat := by simp
  obtain ⟨j3, k3, e3, hk3⟩ := gset_union_loop2 b hb fuel
    (splice d1 k1.toNat (a.toList.drop i1.toNat)) j1 k2 hj1 (by omega) (by omega) (by omega)
  have hout : splice (splice d1 k1.toNat (a.toList.drop i1.toNat)) k2.toNat (b.toList.drop j1.toNat)
      = splice dst 0 (gsetUnion a.toList b.toList) := by
    rw [hk2, ← hlen_a, splice_append _ _ _ _ (by simp; omega), hsp1]
  have hk : k3 = (gsetUnion a.toList b.toList).length.toUInt32 := by
    apply UInt32.toNat.inj
    rw [hk3, hk2]
    show _ = (UInt32.ofNat _).toNat
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    omega
  unfold gset_union_into
  simp only [Option.bind_eq_bind, e1, Option.bind_some, e2, gset_union_loop3_eq, e3, hout, hk]
  rfl

/-- The counting loop of `gset_union_count` counts the same union. -/
theorem gset_union_count_loop (a b : Array UInt64) (ha : a.size < 2 ^ 32) (hb : b.size < 2 ^ 32)
    (fuel : Nat) : ∀ (i j : UInt32) (k : UInt64),
    i.toNat ≤ a.size → j.toNat ≤ b.size →
    k.toNat ≤ i.toNat + j.toNat →
    (a.size - i.toNat) + (b.size - j.toNat) < fuel →
    ∃ i' j' k', gset_union_count.loop1 a b i j k fuel = some (i', j', k') ∧
      i'.toNat ≤ a.size ∧ j'.toNat ≤ b.size ∧
      k'.toNat + (a.size - i'.toNat) + (b.size - j'.toNat) =
        k.toNat + (gsetUnion (a.toList.drop i.toNat) (b.toList.drop j.toNat)).length := by
  induction fuel with
  | zero => intro i j k _ _ _ hf; omega
  | succ fuel ih =>
    intro i j k hi hj hk hf
    unfold gset_union_count.loop1
    by_cases hc : i.toNat < a.size ∧ j.toNat < b.size
    · obtain ⟨hia, hjb⟩ := hc
      have hc1 : decide (i < a.size.toUInt32) = true := decide_eq_true ((lt_size_iff a ha i).mpr hia)
      have hc2 : decide (j < b.size.toUInt32) = true := decide_eq_true ((lt_size_iff b hb j).mpr hjb)
      simp only [hc1, hc2, Bool.and_self, ↓reduceIte]
      have ea := drop_cons_getD a i.toNat 0 hia
      have eb := drop_cons_getD b j.toNat 0 hjb
      have hi1 := toNat_succ i (by omega)
      have hj1 := toNat_succ j (by omega)
      have hk1 : (k + 1).toNat = k.toNat + 1 := by
        rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 by decide]
        exact Nat.mod_eq_of_lt (by omega)
      have key : ∀ (w : UInt64) (i2 j2 : UInt32), i2.toNat ≤ a.size → j2.toNat ≤ b.size →
          i.toNat + j.toNat < i2.toNat + j2.toNat →
          gsetUnion (a.toList.drop i.toNat) (b.toList.drop j.toNat) =
            w :: gsetUnion (a.toList.drop i2.toNat) (b.toList.drop j2.toNat) →
          (a.size - i2.toNat) + (b.size - j2.toNat) < fuel →
          ∃ i' j' k', gset_union_count.loop1 a b i2 j2 (k + 1) fuel = some (i', j', k') ∧
            i'.toNat ≤ a.size ∧ j'.toNat ≤ b.size ∧
            k'.toNat + (a.size - i'.toNat) + (b.size - j'.toNat) =
              k.toNat + (gsetUnion (a.toList.drop i.toNat) (b.toList.drop j.toNat)).length := by
        intro w i2 j2 hi2 hj2 hii hu hm
        rw [hu]
        simp only [List.length_cons]
        obtain ⟨i', j', k', heq, h1, h2, h3⟩ := ih i2 j2 (k + 1) hi2 hj2 (by rw [hk1]; omega) hm
        rw [hk1] at h3
        exact ⟨i', j', k', heq, h1, h2, by omega⟩
      have hcc := gsetUnion.eq_3 (a.getD i.toNat 0) (a.toList.drop (i.toNat + 1))
        (b.getD j.toNat 0) (b.toList.drop (j.toNat + 1))
      rw [← ea, ← eb] at hcc
      by_cases hxy : a.getD i.toNat 0 < b.getD j.toNat 0
      · have h2 : decide (a.getD i.toNat 0 ≤ b.getD j.toNat 0) = true :=
          decide_eq_true (UInt64.le_of_lt hxy)
        have h3 : decide (b.getD j.toNat 0 ≤ a.getD i.toNat 0) = false :=
          decide_eq_false (UInt64.not_le.mpr hxy)
        simp only [h2, h3, ↓reduceIte, Bool.false_eq_true, UInt32.add_zero]
        refine key (a.getD i.toNat 0) (i + 1) j (by omega) hj (by omega) ?_ (by omega)
        rw [hcc, if_pos hxy, hi1]
      · by_cases hyx : b.getD j.toNat 0 < a.getD i.toNat 0
        · have h2 : decide (a.getD i.toNat 0 ≤ b.getD j.toNat 0) = false :=
            decide_eq_false (UInt64.not_le.mpr hyx)
          have h3 : decide (b.getD j.toNat 0 ≤ a.getD i.toNat 0) = true :=
            decide_eq_true (UInt64.le_of_lt hyx)
          simp only [h2, h3, ↓reduceIte, Bool.false_eq_true, UInt32.add_zero]
          refine key (b.getD j.toNat 0) i (j + 1) hi (by omega) (by omega) ?_ (by omega)
          rw [hcc, if_neg hxy, if_pos hyx, hj1]
        · have h2 : decide (a.getD i.toNat 0 ≤ b.getD j.toNat 0) = true :=
            decide_eq_true (UInt64.not_lt.mp hyx)
          have h3 : decide (b.getD j.toNat 0 ≤ a.getD i.toNat 0) = true :=
            decide_eq_true (UInt64.not_lt.mp hxy)
          simp only [h2, h3, ↓reduceIte]
          refine key (a.getD i.toNat 0) (i + 1) (j + 1) (by omega) (by omega) (by omega) ?_ (by omega)
          rw [hcc, if_neg hxy, if_neg hyx, hi1, hj1]
    · have hc' : (decide (i < a.size.toUInt32) && decide (j < b.size.toUInt32)) = false := by
        rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not,
          lt_size_iff a ha, lt_size_iff b hb]
        omega
      simp only [hc', Bool.false_eq_true, ↓reduceIte]
      refine ⟨i, j, k, rfl, hi, hj, ?_⟩
      by_cases hia : i.toNat = a.size
      · rw [drop_size a i.toNat (by omega)]
        simp [gsetUnion]; omega
      · rw [drop_size b j.toNat (by omega), gsetUnion_nil_right]
        simp; omega

/-- The tail arithmetic shared by the counting functions: the count so far
plus what is left of both sides, in 64 bits. -/
theorem count_tail {α β : Type} (a : Array α) (b : Array β) (ha : a.size < 2 ^ 32)
    (hb : b.size < 2 ^ 32) (i j : UInt32) (k : UInt64) (hi : i.toNat ≤ a.size) (hj : j.toNat ≤ b.size)
    (n : Nat) (hn : k.toNat + (a.size - i.toNat) + (b.size - j.toNat) = n) (hsmall : n < 2 ^ 64) :
    ((k + ((a.size.toUInt32) - i).toUInt64) + ((b.size.toUInt32) - j).toUInt64).toNat = n := by
  have h1 : ((a.size.toUInt32) - i).toNat = a.size - i.toNat := by
    rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, size_toUInt32 a ha]; exact hi),
      size_toUInt32 a ha]
  have h2 : ((b.size.toUInt32) - j).toNat = b.size - j.toNat := by
    rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, size_toUInt32 b hb]; exact hj),
      size_toUInt32 b hb]
  rw [UInt64.toNat_add, UInt64.toNat_add, UInt32.toNat_toUInt64, UInt32.toNat_toUInt64, h1, h2]
  omega

/-- The capacity test shared by the merges: the 64-bit sum of two lengths
against a third. -/
theorem sum_fits {α β γ : Type} (a : Array α) (b : Array β) (dst : Array γ) (ha : a.size < 2 ^ 32)
    (hb : b.size < 2 ^ 32) (hd : dst.size < 2 ^ 32) :
    (((a.size.toUInt32).toUInt64) + ((b.size.toUInt32).toUInt64)) ≤ ((dst.size.toUInt32).toUInt64) ↔
      a.size + b.size ≤ dst.size := by
  rw [UInt64.le_iff_toNat_le, UInt64.toNat_add, UInt32.toNat_toUInt64, UInt32.toNat_toUInt64,
    UInt32.toNat_toUInt64, size_toUInt32 a ha, size_toUInt32 b hb, size_toUInt32 dst hd]
  omega

theorem le_size64 {γ : Type} (dst : Array γ) (hd : dst.size < 2 ^ 32) (c : UInt64) :
    c ≤ ((dst.size.toUInt32).toUInt64) ↔ c.toNat ≤ dst.size := by
  rw [UInt64.le_iff_toNat_le, UInt32.toNat_toUInt64, size_toUInt32 dst hd]

theorem gset_union_count_spec (a b : Array UInt64) (ha : a.size < 2 ^ 32) (hb : b.size < 2 ^ 32)
    (fuel : Nat) (hf : a.size + b.size < fuel) :
    ∃ c, gset_union_count a b fuel = some c ∧ c.toNat = (gsetUnion a.toList b.toList).length := by
  obtain ⟨i', j', k', heq, hi, hj, hk⟩ :=
    gset_union_count_loop a b ha hb fuel 0 0 0 (by simp) (by simp) (by simp) (by simp; omega)
  simp only [UInt32.toNat_zero, List.drop_zero, UInt64.toNat_zero, Nat.zero_add] at hk
  have hle := gsetUnion_length_le a.toList b.toList
  simp only [Array.length_toList] at hle
  refine ⟨_, ?_, count_tail a b ha hb i' j' k' hi hj _ hk (by omega)⟩
  unfold gset_union_count
  simp only [Option.bind_eq_bind, heq, Option.bind_some]
  rfl

/-- **`gset_merge` refines the two-pointer union.** For sources and a
destination whose lengths fit the 32-bit span length and fuel above the two
source lengths, the merge returns `Ok` with the length of the union and the
union stored at the front of the destination exactly when the union fits,
and `Err(.Full)` with the destination untouched otherwise. -/
theorem gset_merge_spec (dst a b : Array UInt64) (hd : dst.size < 2 ^ 32)
    (ha : a.size < 2 ^ 32) (hb : b.size < 2 ^ 32) (fuel : Nat) (hf : a.size + b.size < fuel) :
    gset_merge dst a b fuel =
      if (gsetUnion a.toList b.toList).length ≤ dst.size then
        some (.Ok (gsetUnion a.toList b.toList).length.toUInt32,
          splice dst 0 (gsetUnion a.toList b.toList))
      else some (.Err .Full, dst) := by
  have hle := gsetUnion_length_le a.toList b.toList
  simp only [Array.length_toList] at hle
  unfold gset_merge
  by_cases hsum : a.size + b.size ≤ dst.size
  · have hc : decide ((((a.size.toUInt32).toUInt64) + ((b.size.toUInt32).toUInt64)) ≤
        ((dst.size.toUInt32).toUInt64)) = true := decide_eq_true ((sum_fits a b dst ha hb hd).mpr hsum)
    have hcap : (gsetUnion a.toList b.toList).length ≤ dst.size := by omega
    simp only [hc, ↓reduceIte, Option.bind_eq_bind, Option.pure_def, Option.bind_some,
      gset_union_into_spec dst a b hd ha hb hcap fuel hf, if_pos hcap]
  · have hc : decide ((((a.size.toUInt32).toUInt64) + ((b.size.toUInt32).toUInt64)) ≤
        ((dst.size.toUInt32).toUInt64)) = false :=
      decide_eq_false (fun h => hsum ((sum_fits a b dst ha hb hd).mp h))
    obtain ⟨c, hcount, hcn⟩ := gset_union_count_spec a b ha hb fuel hf
    simp only [hc, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind, Option.pure_def,
      Option.bind_some, hcount]
    by_cases hcap : (gsetUnion a.toList b.toList).length ≤ dst.size
    · have hc2 : decide (c ≤ ((dst.size.toUInt32).toUInt64)) = true :=
        decide_eq_true ((le_size64 dst hd c).mpr (by omega))
      simp only [hc2, ↓reduceIte, Option.bind_some,
        gset_union_into_spec dst a b hd ha hb hcap fuel hf, if_pos hcap]
    · have hc2 : decide (c ≤ ((dst.size.toUInt32).toUInt64)) = false :=
        decide_eq_false (fun h => hcap (by have := (le_size64 dst hd c).mp h; omega))
      simp only [hc2, Bool.false_eq_true, ↓reduceIte, if_neg hcap, Option.bind_some]

/-! ## G-Set: the union is the model's join -/

/-- The abstraction of a G-Set layout: the set of its words. -/
def gsetOf (l : List UInt64) : UInt64 → Prop := fun x => x ∈ l

/-- A valid G-Set layout: strictly increasing words (what `gset_valid`
checks). -/
def GSetValid (l : List UInt64) : Prop := l.Pairwise (· < ·)

theorem gsetUnion_mem (la lb : List UInt64) (z : UInt64) :
    z ∈ gsetUnion la lb ↔ z ∈ la ∨ z ∈ lb := by
  fun_induction gsetUnion la lb with
  | case1 lb => simp
  | case2 x la => simp
  | case3 x la y lb hxy ih => simp only [List.mem_cons, ih]; grind
  | case4 x la y lb hxy hyx ih => simp only [List.mem_cons, ih]; grind
  | case5 x la y lb hxy hyx ih =>
    have hxe : x = y := UInt64.le_antisymm (UInt64.not_lt.mp hyx) (UInt64.not_lt.mp hxy)
    simp only [List.mem_cons, ih]; grind

theorem gsetUnion_valid (la lb : List UInt64) (ha : GSetValid la) (hb : GSetValid lb) :
    GSetValid (gsetUnion la lb) := by
  unfold GSetValid at *
  fun_induction gsetUnion la lb with
  | case1 lb => exact hb
  | case2 x la => exact ha
  | case3 x la y lb hxy ih =>
    have ha' := List.pairwise_cons.mp ha
    have hb' := List.pairwise_cons.mp hb
    refine List.pairwise_cons.mpr ⟨?_, ih ha'.2 hb⟩
    intro z hz
    rcases (gsetUnion_mem _ _ z).mp hz with h | h
    · exact ha'.1 z h
    · rcases List.mem_cons.mp h with h | h
      · rw [h]; exact hxy
      · exact UInt64.lt_trans hxy (hb'.1 z h)
  | case4 x la y lb hxy hyx ih =>
    have ha' := List.pairwise_cons.mp ha
    have hb' := List.pairwise_cons.mp hb
    refine List.pairwise_cons.mpr ⟨?_, ih ha hb'.2⟩
    intro z hz
    rcases (gsetUnion_mem _ _ z).mp hz with h | h
    · rcases List.mem_cons.mp h with h | h
      · rw [h]; exact hyx
      · exact UInt64.lt_trans hyx (ha'.1 z h)
    · exact hb'.1 z h
  | case5 x la y lb hxy hyx ih =>
    have hxe : x = y := UInt64.le_antisymm (UInt64.not_lt.mp hyx) (UInt64.not_lt.mp hxy)
    have ha' := List.pairwise_cons.mp ha
    have hb' := List.pairwise_cons.mp hb
    refine List.pairwise_cons.mpr ⟨?_, ih ha'.2 hb'.2⟩
    intro z hz
    rcases (gsetUnion_mem _ _ z).mp hz with h | h
    · exact ha'.1 z h
    · rw [hxe]; exact hb'.1 z h

/-- **The two-pointer union is the join of the G-Set model** (`setLattice`,
sets under union), for all lists. -/
theorem gsetUnion_refines (la lb : List UInt64) :
    gsetOf (gsetUnion la lb) = (setLattice UInt64).join (gsetOf la) (gsetOf lb) :=
  funext fun z => propext (gsetUnion_mem la lb z)

/-- Valid layouts are canonical: equal sets, equal words (`Sorted.ext`). -/
theorem gsetOf_inj (la lb : List UInt64) (ha : GSetValid la) (hb : GSetValid lb)
    (h : gsetOf la = gsetOf lb) : la = lb :=
  Sorted.ext (· < ·) (fun a => UInt64.lt_irrefl a) (fun _ _ _ => UInt64.lt_trans) la lb ha hb
    (fun x => by
      have hx : (x ∈ la) = (x ∈ lb) := congrFun h x
      rw [hx])

theorem gsetUnion_comm (la lb : List UInt64) (ha : GSetValid la) (hb : GSetValid lb) :
    gsetUnion la lb = gsetUnion lb la := by
  apply gsetOf_inj _ _ (gsetUnion_valid la lb ha hb) (gsetUnion_valid lb la hb ha)
  rw [gsetUnion_refines, gsetUnion_refines, (setLattice UInt64).comm]

theorem gsetUnion_assoc (la lb lc : List UInt64) (ha : GSetValid la) (hb : GSetValid lb)
    (hc : GSetValid lc) : gsetUnion (gsetUnion la lb) lc = gsetUnion la (gsetUnion lb lc) := by
  apply gsetOf_inj _ _ (gsetUnion_valid _ _ (gsetUnion_valid la lb ha hb) hc)
    (gsetUnion_valid _ _ ha (gsetUnion_valid lb lc hb hc))
  rw [gsetUnion_refines, gsetUnion_refines, gsetUnion_refines, gsetUnion_refines,
    (setLattice UInt64).assoc]

theorem gsetUnion_idem (la : List UInt64) (ha : GSetValid la) : gsetUnion la la = la := by
  apply gsetOf_inj _ _ (gsetUnion_valid la la ha ha) ha
  rw [gsetUnion_refines, (setLattice UInt64).idem]

/-- **The extracted G-Set merge is a join-semilattice on valid states.** By
`gset_merge_spec` the live prefix `gset_merge` leaves is `gsetUnion` of its
sources; on strictly increasing layouts that function is commutative,
associative and idempotent, so `Semilattice.converges` applies to it. -/
def gsetMergeLattice : Semilattice { l : List UInt64 // GSetValid l } where
  join := fun x y => ⟨gsetUnion x.1 y.1, gsetUnion_valid x.1 y.1 x.2 y.2⟩
  comm := fun x y => Subtype.ext (gsetUnion_comm x.1 y.1 x.2 y.2)
  assoc := fun x y z => Subtype.ext (gsetUnion_assoc x.1 y.1 z.1 x.2 y.2 z.2)
  idem := fun x => Subtype.ext (gsetUnion_idem x.1 x.2)

/-- **`gset_merge` refines the model.** For strictly increasing sources that
fit, with the lengths inside the 32-bit span range and fuel above the two
source lengths, the extracted merge returns `Ok n`; the first `n` words of
the destination are strictly increasing and denote the union of the two
sets — the join of `setLattice` — and the rest of the destination is as it
was. -/
theorem gset_merge_refines (dst a b : Array UInt64) (hd : dst.size < 2 ^ 32)
    (ha : a.size < 2 ^ 32) (hb : b.size < 2 ^ 32) (va : GSetValid a.toList) (vb : GSetValid b.toList)
    (hcap : (gsetUnion a.toList b.toList).length ≤ dst.size)
    (fuel : Nat) (hf : a.size + b.size < fuel) :
    ∃ n out, gset_merge dst a b fuel = some (.Ok n, out) ∧ out.size = dst.size ∧
      GSetValid (out.toList.take n.toNat) ∧
      gsetOf (out.toList.take n.toNat) = (setLattice UInt64).join (gsetOf a.toList) (gsetOf b.toList) ∧
      out.toList.drop n.toNat = dst.toList.drop n.toNat := by
  have hn : ((gsetUnion a.toList b.toList).length.toUInt32).toNat = (gsetUnion a.toList b.toList).length := by
    show (UInt32.ofNat _).toNat = _
    rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨_, _, by rw [gset_merge_spec dst a b hd ha hb fuel hf, if_pos hcap],
    splice_size _ _ _ (by omega), ?_, ?_, ?_⟩
  · rw [hn, splice_take]; exact gsetUnion_valid _ _ va vb
  · rw [hn, splice_take]; exact gsetUnion_refines _ _
  · rw [hn, splice_drop]

/-- The capacity hypothesis of `gset_merge_refines` holds whenever the two
source lengths together fit. -/
theorem gset_merge_fits (dst a b : Array UInt64) (h : a.size + b.size ≤ dst.size) :
    (gsetUnion a.toList b.toList).length ≤ dst.size := by
  have := gsetUnion_length_le a.toList b.toList
  simp only [Array.length_toList] at this
  omega

/-- **The extracted merge is commutative** on valid states: the same result
and the same destination, whichever source comes first. -/
theorem gset_merge_comm (dst a b : Array UInt64) (hd : dst.size < 2 ^ 32)
    (ha : a.size < 2 ^ 32) (hb : b.size < 2 ^ 32) (va : GSetValid a.toList) (vb : GSetValid b.toList)
    (fuel : Nat) (hf : a.size + b.size < fuel) :
    gset_merge dst a b fuel = gset_merge dst b a fuel := by
  rw [gset_merge_spec dst a b hd ha hb fuel hf, gset_merge_spec dst b a hd hb ha fuel (by omega),
    gsetUnion_comm _ _ va vb]

/-- **The extracted merge is idempotent** on valid states: merging a state
with itself stores that state. -/
theorem gset_merge_idem (dst a : Array UInt64) (hd : dst.size < 2 ^ 32) (ha : a.size ≤ dst.size)
    (va : GSetValid a.toList) (fuel : Nat) (hf : a.size + a.size < fuel) :
    gset_merge dst a a fuel = some (.Ok a.size.toUInt32, splice dst 0 a.toList) := by
  rw [gset_merge_spec dst a a hd (by omega) (by omega) fuel hf, gsetUnion_idem _ va,
    if_pos (by simpa using ha)]
  simp

/-- What a successful merge returned: the live prefix is the union. -/
theorem gset_merge_ok (dst a b out : Array UInt64) (n : UInt32) (hd : dst.size < 2 ^ 32)
    (ha : a.size < 2 ^ 32) (hb : b.size < 2 ^ 32) (fuel : Nat) (hf : a.size + b.size < fuel)
    (h : gset_merge dst a b fuel = some (.Ok n, out)) :
    out.toList.take n.toNat = gsetUnion a.toList b.toList := by
  rw [gset_merge_spec dst a b hd ha hb fuel hf] at h
  split at h
  · rename_i hcap
    have hn : ((gsetUnion a.toList b.toList).length.toUInt32).toNat = (gsetUnion a.toList b.toList).length := by
      show (UInt32.ofNat _).toNat = _
      rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    simp only [Option.some.injEq, Prod.mk.injEq, Result_u32_Error.Ok.injEq] at h
    rw [← h.1, ← h.2, hn, splice_take]
  · simp at h

/-- **The extracted merge is associative** on valid states. Merge `a` with
`b` and the result with `c`, or `b` with `c` and `a` with the result: when
the four calls succeed, whatever the destinations, the two final live
prefixes are the same words. `x` and `y` are the intermediate states handed
on (the live prefixes of the first calls). -/
theorem gset_merge_assoc (d₁ d₂ d₃ d₄ a b c x y o₁ o₂ p₁ p₂ : Array UInt64) (n₁ n₂ m₁ m₂ : UInt32)
    (hd₁ : d₁.size < 2 ^ 32) (hd₂ : d₂.size < 2 ^ 32) (hd₃ : d₃.size < 2 ^ 32) (hd₄ : d₄.size < 2 ^ 32)
    (ha : a.size < 2 ^ 32) (hb : b.size < 2 ^ 32) (hc : c.size < 2 ^ 32)
    (va : GSetValid a.toList) (vb : GSetValid b.toList) (vc : GSetValid c.toList)
    (fuel : Nat) (hf : a.size + b.size + c.size < fuel)
    (h₁ : gset_merge d₁ a b fuel = some (.Ok n₁, o₁)) (hx : x.toList = o₁.toList.take n₁.toNat)
    (h₂ : gset_merge d₂ x c fuel = some (.Ok n₂, o₂))
    (h₃ : gset_merge d₃ b c fuel = some (.Ok m₁, p₁)) (hy : y.toList = p₁.toList.take m₁.toNat)
    (h₄ : gset_merge d₄ a y fuel = some (.Ok m₂, p₂)) :
    o₂.toList.take n₂.toNat = p₂.toList.take m₂.toNat := by
  have e₁ := gset_merge_ok d₁ a b o₁ n₁ hd₁ ha hb fuel (by omega) h₁
  have e₃ := gset_merge_ok d₃ b c p₁ m₁ hd₃ hb hc fuel (by omega) h₃
  rw [e₁] at hx
  rw [e₃] at hy
  have hxl : x.size ≤ a.size + b.size := by
    have := gsetUnion_length_le a.toList b.toList
    rw [← hx] at this; simpa using this
  have hyl : y.size ≤ b.size + c.size := by
    have := gsetUnion_length_le b.toList c.toList
    rw [← hy] at this; simpa using this
  have hxs : x.size < 2 ^ 32 := by
    have := (List.length_take_le n₁.toNat o₁.toList)
    have h2 : x.size = (o₁.toList.take n₁.toNat).length := by rw [e₁, ← hx]; simp
    have h3 := n₁.toNat_lt
    omega
  have hys : y.size < 2 ^ 32 := by
    have := (List.length_take_le m₁.toNat p₁.toList)
    have h2 : y.size = (p₁.toList.take m₁.toNat).length := by rw [e₃, ← hy]; simp
    have h3 := m₁.toNat_lt
    omega
  rw [gset_merge_ok d₂ x c o₂ n₂ hd₂ hxs hc fuel (by omega) h₂,
    gset_merge_ok d₄ a y p₂ m₂ hd₄ ha hys fuel (by omega) h₄, hx, hy,
    gsetUnion_assoc _ _ _ va vb vc]

/-! ## LWW-Element-Set: the two-pointer union -/

/-- The record two sides holding one key merge to: the later add and the
later remove. -/
def lwwJoinElem (x y : LwwElem) : LwwElem :=
  { key := x.key, add := maxJoin x.add y.add, rm := maxJoin x.rm y.rm }

/-- The union of two key-sorted record lists as the loops of
`lwwset_union_into` compute it: the smaller key first, and one merged
record for a key both lists hold. -/
def lwwUnion : List LwwElem → List LwwElem → List LwwElem
  | [], lb => lb
  | x :: la, [] => x :: la
  | x :: la, y :: lb =>
    if x.key < y.key then x :: lwwUnion la (y :: lb)
    else if y.key < x.key then y :: lwwUnion (x :: la) lb
    else lwwJoinElem x y :: lwwUnion la lb
termination_by la lb => la.length + lb.length

theorem lwwUnion_nil_right (la : List LwwElem) : lwwUnion la [] = la := by
  cases la <;> simp [lwwUnion]

theorem lwwUnion_length_le (la lb : List LwwElem) :
    (lwwUnion la lb).length ≤ la.length + lb.length := by
  fun_induction lwwUnion la lb <;> simp_all <;> omega

/-- The first loop of `lwwset_union_into`: it runs until one side is used up,
and what it has stored followed by the two remainders is the union. -/
theorem lwwset_union_loop1 (a b : Array LwwElem) (ha : a.size < 2 ^ 32) (hb : b.size < 2 ^ 32)
    (fuel : Nat) : ∀ (dst : Array LwwElem) (i j k : UInt32),
    i.toNat ≤ a.size → j.toNat ≤ b.size → dst.size < 2 ^ 32 →
    k.toNat + (lwwUnion (a.toList.drop i.toNat) (b.toList.drop j.toNat)).length ≤ dst.size →
    (a.size - i.toNat) + (b.size - j.toNat) < fuel →
    ∃ dst' i' j' k', lwwset_union_into.loop1 dst a b i j k fuel = some (dst', i', j', k') ∧
      i'.toNat ≤ a.size ∧ j'.toNat ≤ b.size ∧ (i'.toNat = a.size ∨ j'.toNat = b.size) ∧
      dst'.size = dst.size ∧
      k'.toNat + (a.size - i'.toNat) + (b.size - j'.toNat) =
        k.toNat + (lwwUnion (a.toList.drop i.toNat) (b.toList.drop j.toNat)).length ∧
      splice dst' k'.toNat (a.toList.drop i'.toNat ++ b.toList.drop j'.toNat) =
        splice dst k.toNat (lwwUnion (a.toList.drop i.toNat) (b.toList.drop j.toNat)) := by
  induction fuel with
  | zero => intro dst i j k _ _ _ _ hf; omega
  | succ fuel ih =>
    intro dst i j k hi hj hd hcap hf
    unfold lwwset_union_into.loop1
    by_cases hc : i.toNat < a.size ∧ j.toNat < b.size
    · obtain ⟨hia, hjb⟩ := hc
      have hc1 : decide (i < a.size.toUInt32) = true := decide_eq_true ((lt_size_iff a ha i).mpr hia)
      have hc2 : decide (j < b.size.toUInt32) = true := decide_eq_true ((lt_size_iff b hb j).mpr hjb)
      simp only [hc1, hc2, Bool.and_self, ↓reduceIte]
      have ea := drop_cons_getD a i.toNat default hia
      have eb := drop_cons_getD b j.toNat default hjb
      have hi1 := toNat_succ i (by omega)
      have hj1 := toNat_succ j (by omega)
      -- One step: `w` is stored, the pointers move to `i2` and `j2`.
      have key : ∀ (w : LwwElem) (i2 j2 : UInt32), i2.toNat ≤ a.size → j2.toNat ≤ b.size →
          lwwUnion (a.toList.drop i.toNat) (b.toList.drop j.toNat) =
            w :: lwwUnion (a.toList.drop i2.toNat) (b.toList.drop j2.toNat) →
          (a.size - i2.toNat) + (b.size - j2.toNat) < fuel →
          ∃ dst' i' j' k', lwwset_union_into.loop1 (dst.setIfInBounds k.toNat w) a b i2 j2 (k + 1) fuel =
              some (dst', i', j', k') ∧
            i'.toNat ≤ a.size ∧ j'.toNat ≤ b.size ∧ (i'.toNat = a.size ∨ j'.toNat = b.size) ∧
            dst'.size = dst.size ∧
            k'.toNat + (a.size - i'.toNat) + (b.size - j'.toNat) =
              k.toNat + (lwwUnion (a.toList.drop i.toNat) (b.toList.drop j.toNat)).length ∧
            splice dst' k'.toNat (a.toList.drop i'.toNat ++ b.toList.drop j'.toNat) =
              splice dst k.toNat (lwwUnion (a.toList.drop i.toNat) (b.toList.drop j.toNat)) := by
        intro w i2 j2 hi2 hj2 hu hm
        rw [hu] at hcap ⊢
        simp only [List.length_cons] at hcap ⊢
        have hk1 := toNat_succ k (by omega)
        obtain ⟨dst', i', j', k', heq, h1, h2, h3, h4, h5, h6⟩ :=
          ih (dst.setIfInBounds k.toNat w) i2 j2 (k + 1) hi2 hj2
            (by rw [Array.size_setIfInBounds]; exact hd)
            (by rw [Array.size_setIfInBounds, hk1]; omega) hm
        rw [hk1] at h5 h6
        rw [Array.size_setIfInBounds] at h4
        refine ⟨dst', i', j', k', heq, h1, h2, h3, h4, by omega, ?_⟩
        rw [h6, splice_cons dst k.toNat w _ (by omega)]
      have hcc := lwwUnion.eq_3 (a.getD i.toNat default) (a.toList.drop (i.toNat + 1))
        (b.getD j.toNat default) (b.toList.drop (j.toNat + 1))
      rw [← ea, ← eb] at hcc
      by_cases hxy : (a.getD i.toNat default).key < (b.getD j.toNat default).key
      · have h1 : decide ((a.getD i.toNat default).key < (b.getD j.toNat default).key) = true := decide_eq_true hxy
        have h2 : decide ((a.getD i.toNat default).key ≤ (b.getD j.toNat default).key) = true :=
          decide_eq_true (UInt64.le_of_lt hxy)
        have h3 : decide ((b.getD j.toNat default).key ≤ (a.getD i.toNat default).key) = false :=
          decide_eq_false (UInt64.not_le.mpr hxy)
        simp only [h1, h2, h3, ↓reduceIte, Bool.false_eq_true, UInt32.add_zero, Option.pure_def,
          Option.bind_eq_bind, Option.bind_some]
        refine key _ (i + 1) j (by omega) hj ?_ (by omega)
        rw [hcc, if_pos hxy, hi1]
      · by_cases hyx : (b.getD j.toNat default).key < (a.getD i.toNat default).key
        · have h1 : decide ((a.getD i.toNat default).key < (b.getD j.toNat default).key) = false := decide_eq_false hxy
          have h2 : decide ((a.getD i.toNat default).key ≤ (b.getD j.toNat default).key) = false :=
            decide_eq_false (UInt64.not_le.mpr hyx)
          have h3 : decide ((b.getD j.toNat default).key ≤ (a.getD i.toNat default).key) = true :=
            decide_eq_true (UInt64.le_of_lt hyx)
          have h4 : decide ((b.getD j.toNat default).key < (a.getD i.toNat default).key) = true :=
            decide_eq_true hyx
          simp only [h1, h2, h3, h4, ↓reduceIte, Bool.false_eq_true, UInt32.add_zero, Option.pure_def,
            Option.bind_eq_bind, Option.bind_some]
          refine key _ i (j + 1) hi (by omega) ?_ (by omega)
          rw [hcc, if_neg hxy, if_pos hyx, hj1]
        · have h1 : decide ((a.getD i.toNat default).key < (b.getD j.toNat default).key) = false := decide_eq_false hxy
          have h2 : decide ((a.getD i.toNat default).key ≤ (b.getD j.toNat default).key) = true :=
            decide_eq_true (UInt64.not_lt.mp hyx)
          have h3 : decide ((b.getD j.toNat default).key ≤ (a.getD i.toNat default).key) = true :=
            decide_eq_true (UInt64.not_lt.mp hxy)
          have h4 : decide ((b.getD j.toNat default).key < (a.getD i.toNat default).key) = false :=
            decide_eq_false hyx
          simp only [h1, h2, h3, h4, ↓reduceIte, Bool.false_eq_true, Option.pure_def,
            Option.bind_eq_bind, Option.bind_some, max_merge_eq]
          refine key (lwwJoinElem (a.getD i.toNat default) (b.getD j.toNat default)) (i + 1) (j + 1) (by omega) (by omega) ?_ (by omega)
          rw [hcc, if_neg hxy, if_neg hyx, hi1, hj1]
    · have hc' : (decide (i < a.size.toUInt32) && decide (j < b.size.toUInt32)) = false := by
        rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not,
          lt_size_iff a ha, lt_size_iff b hb]
        omega
      simp only [hc', Bool.false_eq_true, ↓reduceIte]
      refine ⟨dst, i, j, k, rfl, hi, hj, by omega, rfl, ?_, ?_⟩
      · by_cases hia : i.toNat = a.size
        · rw [drop_size a i.toNat (by omega)]
          simp [lwwUnion]; omega
        · rw [drop_size b j.toNat (by omega), lwwUnion_nil_right]
          simp; omega
      · by_cases hia : i.toNat = a.size
        · rw [drop_size a i.toNat (by omega)]
          simp [lwwUnion]
        · rw [drop_size b j.toNat (by omega), lwwUnion_nil_right]
          simp

/-- The second loop of `lwwset_union_into` stores what is left of `a`. -/
theorem lwwset_union_loop2 (a : Array LwwElem) (ha : a.size < 2 ^ 32) (fuel : Nat) :
    ∀ (dst : Array LwwElem) (i k : UInt32),
    i.toNat ≤ a.size → dst.size < 2 ^ 32 → k.toNat + (a.size - i.toNat) ≤ dst.size →
    a.size - i.toNat < fuel →
    ∃ i' k', lwwset_union_into.loop2 dst a i k fuel =
        some (splice dst k.toNat (a.toList.drop i.toNat), i', k') ∧
      k'.toNat = k.toNat + (a.size - i.toNat) := by
  induction fuel with
  | zero => intro dst i k _ _ _ hf; omega
  | succ fuel ih =>
    intro dst i k hi hd hcap hf
    unfold lwwset_union_into.loop2
    by_cases hia : i.toNat < a.size
    · have hc1 : decide (i < a.size.toUInt32) = true := decide_eq_true ((lt_size_iff a ha i).mpr hia)
      simp only [hc1, ↓reduceIte]
      have hi1 := toNat_succ i (by omega)
      have hk1 := toNat_succ k (by omega)
      obtain ⟨i', k', heq, hk'⟩ := ih (dst.setIfInBounds k.toNat (a.getD i.toNat default)) (i + 1) (k + 1)
        (by omega) (by rw [Array.size_setIfInBounds]; exact hd)
        (by rw [Array.size_setIfInBounds, hk1, hi1]; omega) (by omega)
      rw [hk1, hi1, splice_cons dst k.toNat _ _ (by omega), ← drop_cons_getD a i.toNat default hia] at heq
      exact ⟨i', k', heq, by rw [hk', hk1, hi1]; omega⟩
    · have hc1 : decide (i < a.size.toUInt32) = false :=
        decide_eq_false (fun h => hia ((lt_size_iff a ha i).mp h))
      simp only [hc1, Bool.false_eq_true, ↓reduceIte]
      refine ⟨i, k, ?_, by omega⟩
      rw [drop_size a i.toNat (by omega), splice_nil]
      rfl

/-- The third loop is the second, on the other source. -/
theorem lwwset_union_loop3_eq (fuel : Nat) : ∀ (dst b : Array LwwElem) (j k : UInt32),
    lwwset_union_into.loop3 dst b j k fuel = lwwset_union_into.loop2 dst b j k fuel := by
  induction fuel with
  | zero => intro dst b j k; rfl
  | succ fuel ih =>
    intro dst b j k
    unfold lwwset_union_into.loop3 lwwset_union_into.loop2
    simp only [ih]

/-- **`lwwset_union_into` stores the two-pointer union** and returns its
length, when the union fits. -/
theorem lwwset_union_into_spec (dst a b : Array LwwElem) (hd : dst.size < 2 ^ 32)
    (ha : a.size < 2 ^ 32) (hb : b.size < 2 ^ 32)
    (hcap : (lwwUnion a.toList b.toList).length ≤ dst.size)
    (fuel : Nat) (hf : a.size + b.size < fuel) :
    lwwset_union_into dst a b fuel =
      some ((lwwUnion a.toList b.toList).length.toUInt32, splice dst 0 (lwwUnion a.toList b.toList)) := by
  obtain ⟨d1, i1, j1, k1, e1, hi1, hj1, hor, hs1, hk1, hsp1⟩ :=
    lwwset_union_loop1 a b ha hb fuel dst 0 0 0 (by simp) (by simp) hd (by simpa using hcap)
      (by simp; omega)
  simp only [UInt32.toNat_zero, List.drop_zero, Nat.zero_add] at hk1 hsp1
  obtain ⟨i2, k2, e2, hk2⟩ := lwwset_union_loop2 a ha fuel d1 i1 k1 hi1 (by omega) (by omega) (by omega)
  have hs2 : (splice d1 k1.toNat (a.toList.drop i1.toNat)).size = d1.size :=
    splice_size _ _ _ (by simp; omega)
  have hlen_a : (a.toList.drop i1.toNat).length = a.size - i1.toNat := by simp
  obtain ⟨j3, k3, e3, hk3⟩ := lwwset_union_loop2 b hb fuel
    (splice d1 k1.toNat (a.toList.drop i1.toNat)) j1 k2 hj1 (by omega) (by omega) (by omega)
  have hout : splice (splice d1 k1.toNat (a.toList.drop i1.toNat)) k2.toNat (b.toList.drop j1.toNat)
      = splice dst 0 (lwwUnion a.toList b.toList) := by
    rw [hk2, ← hlen_a, splice_append _ _ _ _ (by simp; omega), hsp1]
  have hk : k3 = (lwwUnion a.toList b.toList).length.toUInt32 := by
    apply UInt32.toNat.inj
    rw [hk3, hk2]
    show _ = (UInt32.ofNat _).toNat
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    omega
  unfold lwwset_union_into
  simp only [Option.bind_eq_bind, e1, Option.bind_some, e2, lwwset_union_loop3_eq, e3, hout, hk]
  rfl

/-- The counting loop of `lwwset_union_count` counts the same union. -/
theorem lwwset_union_count_loop (a b : Array LwwElem) (ha : a.size < 2 ^ 32) (hb : b.size < 2 ^ 32)
    (fuel : Nat) : ∀ (i j : UInt32) (k : UInt64),
    i.toNat ≤ a.size → j.toNat ≤ b.size →
    k.toNat ≤ i.toNat + j.toNat →
    (a.size - i.toNat) + (b.size - j.toNat) < fuel →
    ∃ i' j' k', lwwset_union_count.loop1 a b i j k fuel = some (i', j', k') ∧
      i'.toNat ≤ a.size ∧ j'.toNat ≤ b.size ∧
      k'.toNat + (a.size - i'.toNat) + (b.size - j'.toNat) =
        k.toNat + (lwwUnion (a.toList.drop i.toNat) (b.toList.drop j.toNat)).length := by
  induction fuel with
  | zero => intro i j k _ _ _ hf; omega
  | succ fuel ih =>
    intro i j k hi hj hk hf
    unfold lwwset_union_count.loop1
    by_cases hc : i.toNat < a.size ∧ j.toNat < b.size
    · obtain ⟨hia, hjb⟩ := hc
      have hc1 : decide (i < a.size.toUInt32) = true := decide_eq_true ((lt_size_iff a ha i).mpr hia)
      have hc2 : decide (j < b.size.toUInt32) = true := decide_eq_true ((lt_size_iff b hb j).mpr hjb)
      simp only [hc1, hc2, Bool.and_self, ↓reduceIte]
      have ea := drop_cons_getD a i.toNat default hia
      have eb := drop_cons_getD b j.toNat default hjb
      have hi1 := toNat_succ i (by omega)
      have hj1 := toNat_succ j (by omega)
      have hk1 : (k + 1).toNat = k.toNat + 1 := by
        rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 by decide]
        exact Nat.mod_eq_of_lt (by omega)
      have key : ∀ (w : LwwElem) (i2 j2 : UInt32), i2.toNat ≤ a.size → j2.toNat ≤ b.size →
          i.toNat + j.toNat < i2.toNat + j2.toNat →
          lwwUnion (a.toList.drop i.toNat) (b.toList.drop j.toNat) =
            w :: lwwUnion (a.toList.drop i2.toNat) (b.toList.drop j2.toNat) →
          (a.size - i2.toNat) + (b.size - j2.toNat) < fuel →
          ∃ i' j' k', lwwset_union_count.loop1 a b i2 j2 (k + 1) fuel = some (i', j', k') ∧
            i'.toNat ≤ a.size ∧ j'.toNat ≤ b.size ∧
            k'.toNat + (a.size - i'.toNat) + (b.size - j'.toNat) =
              k.toNat + (lwwUnion (a.toList.drop i.toNat) (b.toList.drop j.toNat)).length := by
        intro w i2 j2 hi2 hj2 hii hu hm
        rw [hu]
        simp only [List.length_cons]
        obtain ⟨i', j', k', heq, h1, h2, h3⟩ := ih i2 j2 (k + 1) hi2 hj2 (by rw [hk1]; omega) hm
        rw [hk1] at h3
        exact ⟨i', j', k', heq, h1, h2, by omega⟩
      have hcc := lwwUnion.eq_3 (a.getD i.toNat default) (a.toList.drop (i.toNat + 1))
        (b.getD j.toNat default) (b.toList.drop (j.toNat + 1))
      rw [← ea, ← eb] at hcc
      by_cases hxy : (a.getD i.toNat default).key < (b.getD j.toNat default).key
      · have h2 : decide ((a.getD i.toNat default).key ≤ (b.getD j.toNat default).key) = true :=
          decide_eq_true (UInt64.le_of_lt hxy)
        have h3 : decide ((b.getD j.toNat default).key ≤ (a.getD i.toNat default).key) = false :=
          decide_eq_false (UInt64.not_le.mpr hxy)
        simp only [h2, h3, ↓reduceIte, Bool.false_eq_true, UInt32.add_zero]
        refine key (a.getD i.toNat default) (i + 1) j (by omega) hj (by omega) ?_ (by omega)
        rw [hcc, if_pos hxy, hi1]
      · by_cases hyx : (b.getD j.toNat default).key < (a.getD i.toNat default).key
        · have h2 : decide ((a.getD i.toNat default).key ≤ (b.getD j.toNat default).key) = false :=
            decide_eq_false (UInt64.not_le.mpr hyx)
          have h3 : decide ((b.getD j.toNat default).key ≤ (a.getD i.toNat default).key) = true :=
            decide_eq_true (UInt64.le_of_lt hyx)
          simp only [h2, h3, ↓reduceIte, Bool.false_eq_true, UInt32.add_zero]
          refine key (b.getD j.toNat default) i (j + 1) hi (by omega) (by omega) ?_ (by omega)
          rw [hcc, if_neg hxy, if_pos hyx, hj1]
        · have h2 : decide ((a.getD i.toNat default).key ≤ (b.getD j.toNat default).key) = true :=
            decide_eq_true (UInt64.not_lt.mp hyx)
          have h3 : decide ((b.getD j.toNat default).key ≤ (a.getD i.toNat default).key) = true :=
            decide_eq_true (UInt64.not_lt.mp hxy)
          simp only [h2, h3, ↓reduceIte]
          refine key (lwwJoinElem (a.getD i.toNat default) (b.getD j.toNat default)) (i + 1) (j + 1) (by omega) (by omega) (by omega) ?_ (by omega)
          rw [hcc, if_neg hxy, if_neg hyx, hi1, hj1]
    · have hc' : (decide (i < a.size.toUInt32) && decide (j < b.size.toUInt32)) = false := by
        rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not,
          lt_size_iff a ha, lt_size_iff b hb]
        omega
      simp only [hc', Bool.false_eq_true, ↓reduceIte]
      refine ⟨i, j, k, rfl, hi, hj, ?_⟩
      by_cases hia : i.toNat = a.size
      · rw [drop_size a i.toNat (by omega)]
        simp [lwwUnion]; omega
      · rw [drop_size b j.toNat (by omega), lwwUnion_nil_right]
        simp; omega

theorem lwwset_union_count_spec (a b : Array LwwElem) (ha : a.size < 2 ^ 32) (hb : b.size < 2 ^ 32)
    (fuel : Nat) (hf : a.size + b.size < fuel) :
    ∃ c, lwwset_union_count a b fuel = some c ∧ c.toNat = (lwwUnion a.toList b.toList).length := by
  obtain ⟨i', j', k', heq, hi, hj, hk⟩ :=
    lwwset_union_count_loop a b ha hb fuel 0 0 0 (by simp) (by simp) (by simp) (by simp; omega)
  simp only [UInt32.toNat_zero, List.drop_zero, UInt64.toNat_zero, Nat.zero_add] at hk
  have hle := lwwUnion_length_le a.toList b.toList
  simp only [Array.length_toList] at hle
  refine ⟨_, ?_, count_tail a b ha hb i' j' k' hi hj _ hk (by omega)⟩
  unfold lwwset_union_count
  simp only [Option.bind_eq_bind, heq, Option.bind_some]
  rfl

/-- **`lwwset_merge` refines the two-pointer union.** For sources and a
destination whose lengths fit the 32-bit span length and fuel above the two
source lengths, the merge returns `Ok` with the length of the union and the
union stored at the front of the destination exactly when the union fits,
and `Err(.Full)` with the destination untouched otherwise. -/
theorem lwwset_merge_spec (dst a b : Array LwwElem) (hd : dst.size < 2 ^ 32)
    (ha : a.size < 2 ^ 32) (hb : b.size < 2 ^ 32) (fuel : Nat) (hf : a.size + b.size < fuel) :
    lwwset_merge dst a b fuel =
      if (lwwUnion a.toList b.toList).length ≤ dst.size then
        some (.Ok (lwwUnion a.toList b.toList).length.toUInt32,
          splice dst 0 (lwwUnion a.toList b.toList))
      else some (.Err .Full, dst) := by
  have hle := lwwUnion_length_le a.toList b.toList
  simp only [Array.length_toList] at hle
  unfold lwwset_merge
  by_cases hsum : a.size + b.size ≤ dst.size
  · have hc : decide ((((a.size.toUInt32).toUInt64) + ((b.size.toUInt32).toUInt64)) ≤
        ((dst.size.toUInt32).toUInt64)) = true := decide_eq_true ((sum_fits a b dst ha hb hd).mpr hsum)
    have hcap : (lwwUnion a.toList b.toList).length ≤ dst.size := by omega
    simp only [hc, ↓reduceIte, Option.bind_eq_bind, Option.pure_def, Option.bind_some,
      lwwset_union_into_spec dst a b hd ha hb hcap fuel hf, if_pos hcap]
  · have hc : decide ((((a.size.toUInt32).toUInt64) + ((b.size.toUInt32).toUInt64)) ≤
        ((dst.size.toUInt32).toUInt64)) = false :=
      decide_eq_false (fun h => hsum ((sum_fits a b dst ha hb hd).mp h))
    obtain ⟨c, hcount, hcn⟩ := lwwset_union_count_spec a b ha hb fuel hf
    simp only [hc, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind, Option.pure_def,
      Option.bind_some, hcount]
    by_cases hcap : (lwwUnion a.toList b.toList).length ≤ dst.size
    · have hc2 : decide (c ≤ ((dst.size.toUInt32).toUInt64)) = true :=
        decide_eq_true ((le_size64 dst hd c).mpr (by omega))
      simp only [hc2, ↓reduceIte, Option.bind_some,
        lwwset_union_into_spec dst a b hd ha hb hcap fuel hf, if_pos hcap]
    · have hc2 : decide (c ≤ ((dst.size.toUInt32).toUInt64)) = false :=
        decide_eq_false (fun h => hcap (by have := (le_size64 dst hd c).mp h; omega))
      simp only [hc2, Bool.false_eq_true, ↓reduceIte, if_neg hcap, Option.bind_some]


/-! ## LWW-Element-Set: the union is the model's join -/

/-- The abstraction of an LWW-Element-Set layout: per key the add and remove
timestamps of its record, zero ("never") for a key without one. -/
def lwwOf : List LwwElem → UInt64 → Nat × Nat
  | [], _ => (0, 0)
  | e :: l, k => if e.key = k then (e.add.toNat, e.rm.toNat) else lwwOf l k

/-- A valid LWW-Element-Set layout (what `lwwset_valid` checks): keys
strictly increasing, and no record with both timestamps zero. -/
structure LwwValid (l : List LwwElem) : Prop where
  sorted : l.Pairwise (fun x y => x.key < y.key)
  live : ∀ e, e ∈ l → e.add ≠ 0 ∨ e.rm ≠ 0

theorem lwwOf_absent (l : List LwwElem) (k : UInt64) (h : ∀ e, e ∈ l → e.key ≠ k) :
    lwwOf l k = (0, 0) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [lwwOf, if_neg (h e List.mem_cons_self)]
    exact ih (fun e' he' => h e' (List.mem_cons_of_mem e he'))

theorem lwwOf_mem (l : List LwwElem) (hs : l.Pairwise (fun x y => x.key < y.key)) (e : LwwElem)
    (he : e ∈ l) : lwwOf l e.key = (e.add.toNat, e.rm.toNat) := by
  induction l with
  | nil => cases he
  | cons x l ih =>
    have hx := List.pairwise_cons.mp hs
    rcases List.mem_cons.mp he with h | h
    · subst h; rw [lwwOf, if_pos rfl]
    · have hne : x.key ≠ e.key := fun heq => UInt64.lt_irrefl _ (heq ▸ hx.1 e h)
      rw [lwwOf, if_neg hne]
      exact ih hx.2 h

theorem lwwOf_found (l : List LwwElem) (k : UInt64) (h : lwwOf l k ≠ (0, 0)) :
    ∃ e, e ∈ l ∧ e.key = k ∧ lwwOf l k = (e.add.toNat, e.rm.toNat) := by
  induction l with
  | nil => exact absurd rfl h
  | cons x l ih =>
    by_cases hx : x.key = k
    · exact ⟨x, List.mem_cons_self, hx, by rw [lwwOf, if_pos hx]⟩
    · rw [lwwOf, if_neg hx] at h ⊢
      obtain ⟨e, he, hk, hv⟩ := ih h
      exact ⟨e, List.mem_cons_of_mem x he, hk, hv⟩

/-- Every record of the union comes from one side, or is the merge of two
records sharing a key. -/
theorem lwwUnion_mem (la lb : List LwwElem) (e : LwwElem) (he : e ∈ lwwUnion la lb) :
    e ∈ la ∨ e ∈ lb ∨ ∃ x, x ∈ la ∧ ∃ y, y ∈ lb ∧ x.key = y.key ∧ e = lwwJoinElem x y := by
  fun_induction lwwUnion la lb with
  | case1 lb => exact Or.inr (Or.inl he)
  | case2 x la => exact Or.inl he
  | case3 x la y lb hxy ih =>
    rcases List.mem_cons.mp he with h | h
    · exact Or.inl (h ▸ List.mem_cons_self)
    · rcases ih h with h | h | ⟨u, hu, v, hv, huv⟩
      · exact Or.inl (List.mem_cons_of_mem x h)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨u, List.mem_cons_of_mem x hu, v, hv, huv⟩)
  | case4 x la y lb hxy hyx ih =>
    rcases List.mem_cons.mp he with h | h
    · exact Or.inr (Or.inl (h ▸ List.mem_cons_self))
    · rcases ih h with h | h | ⟨u, hu, v, hv, huv⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl (List.mem_cons_of_mem y h))
      · exact Or.inr (Or.inr ⟨u, hu, v, List.mem_cons_of_mem y hv, huv⟩)
  | case5 x la y lb hxy hyx ih =>
    have hxe : x.key = y.key := UInt64.le_antisymm (UInt64.not_lt.mp hyx) (UInt64.not_lt.mp hxy)
    rcases List.mem_cons.mp he with h | h
    · exact Or.inr (Or.inr ⟨x, List.mem_cons_self, y, List.mem_cons_self, hxe, h⟩)
    · rcases ih h with h | h | ⟨u, hu, v, hv, huv⟩
      · exact Or.inl (List.mem_cons_of_mem x h)
      · exact Or.inr (Or.inl (List.mem_cons_of_mem y h))
      · exact Or.inr (Or.inr ⟨u, List.mem_cons_of_mem x hu, v, List.mem_cons_of_mem y hv, huv⟩)

/-- The key of a record of the union is a key of one side. -/
theorem lwwUnion_key (la lb : List LwwElem) (e : LwwElem) (he : e ∈ lwwUnion la lb) :
    (∃ x, x ∈ la ∧ x.key = e.key) ∨ (∃ y, y ∈ lb ∧ y.key = e.key) := by
  rcases lwwUnion_mem la lb e he with h | h | ⟨x, hx, y, _, _, h⟩
  · exact Or.inl ⟨e, h, rfl⟩
  · exact Or.inr ⟨e, h, rfl⟩
  · exact Or.inl ⟨x, hx, by rw [h]; rfl⟩

theorem maxJoin_ne_zero (a b : UInt64) (h : a ≠ 0 ∨ b ≠ 0) : maxJoin a b ≠ 0 := by
  intro hz
  have hn := maxJoin_toNat a b
  rw [hz] at hn
  have ha : a.toNat = 0 := by have : (0 : UInt64).toNat = 0 := rfl; omega
  have hb : b.toNat = 0 := by have : (0 : UInt64).toNat = 0 := rfl; omega
  rcases h with h | h
  · exact h (UInt64.toNat.inj ha)
  · exact h (UInt64.toNat.inj hb)

theorem lwwUnion_sorted (la lb : List LwwElem) (ha : la.Pairwise (fun x y => x.key < y.key))
    (hb : lb.Pairwise (fun x y => x.key < y.key)) :
    (lwwUnion la lb).Pairwise (fun x y => x.key < y.key) := by
  fun_induction lwwUnion la lb with
  | case1 lb => exact hb
  | case2 x la => exact ha
  | case3 x la y lb hxy ih =>
    have ha' := List.pairwise_cons.mp ha
    have hb' := List.pairwise_cons.mp hb
    refine List.pairwise_cons.mpr ⟨?_, ih ha'.2 hb⟩
    intro z hz
    rcases lwwUnion_key _ _ z hz with ⟨u, hu, huk⟩ | ⟨u, hu, huk⟩
    · rw [← huk]; exact ha'.1 u hu
    · rw [← huk]
      rcases List.mem_cons.mp hu with h | h
      · rw [h]; exact hxy
      · exact UInt64.lt_trans hxy (hb'.1 u h)
  | case4 x la y lb hxy hyx ih =>
    have ha' := List.pairwise_cons.mp ha
    have hb' := List.pairwise_cons.mp hb
    refine List.pairwise_cons.mpr ⟨?_, ih ha hb'.2⟩
    intro z hz
    rcases lwwUnion_key _ _ z hz with ⟨u, hu, huk⟩ | ⟨u, hu, huk⟩
    · rw [← huk]
      rcases List.mem_cons.mp hu with h | h
      · rw [h]; exact hyx
      · exact UInt64.lt_trans hyx (ha'.1 u h)
    · rw [← huk]; exact hb'.1 u hu
  | case5 x la y lb hxy hyx ih =>
    have hxe : x.key = y.key := UInt64.le_antisymm (UInt64.not_lt.mp hyx) (UInt64.not_lt.mp hxy)
    have ha' := List.pairwise_cons.mp ha
    have hb' := List.pairwise_cons.mp hb
    refine List.pairwise_cons.mpr ⟨?_, ih ha'.2 hb'.2⟩
    intro z hz
    show x.key < z.key
    rcases lwwUnion_key _ _ z hz with ⟨u, hu, huk⟩ | ⟨u, hu, huk⟩
    · rw [← huk]; exact ha'.1 u hu
    · rw [← huk, hxe]; exact hb'.1 u hu

theorem lwwUnion_valid (la lb : List LwwElem) (ha : LwwValid la) (hb : LwwValid lb) :
    LwwValid (lwwUnion la lb) where
  sorted := lwwUnion_sorted la lb ha.sorted hb.sorted
  live := by
    intro e he
    rcases lwwUnion_mem la lb e he with h | h | ⟨x, hx, y, _, _, h⟩
    · exact ha.live e h
    · exact hb.live e h
    · rw [h]
      rcases ha.live x hx with hx' | hx'
      · exact Or.inl (maxJoin_ne_zero _ _ (Or.inl hx'))
      · exact Or.inr (maxJoin_ne_zero _ _ (Or.inl hx'))

/-- **The two-pointer union is the join of the LWW-Element-Set model**
(`lwwSetLattice`: per key the greatest add and the greatest remove
timestamp), for key-sorted lists. -/
theorem lwwUnion_refines (la lb : List LwwElem) (ha : la.Pairwise (fun x y => x.key < y.key))
    (hb : lb.Pairwise (fun x y => x.key < y.key)) :
    lwwOf (lwwUnion la lb) = (lwwSetLattice UInt64).join (lwwOf la) (lwwOf lb) := by
  funext k
  rw [lwwSet_join_apply]
  fun_induction lwwUnion la lb with
  | case1 lb => simp [lwwOf]
  | case2 x la => simp [lwwOf]
  | case3 x la y lb hxy ih =>
    have ha' := List.pairwise_cons.mp ha
    have hb' := List.pairwise_cons.mp hb
    by_cases hk : x.key = k
    · have hz : lwwOf (y :: lb) k = (0, 0) := by
        apply lwwOf_absent
        intro e he heq
        rcases List.mem_cons.mp he with h | h
        · rw [h] at heq; rw [hk, heq] at hxy; exact UInt64.lt_irrefl _ hxy
        · have := UInt64.lt_trans hxy (hb'.1 e h)
          rw [heq, hk] at this; exact UInt64.lt_irrefl _ this
      rw [hz]
      simp [lwwOf, hk]
    · rw [lwwOf, if_neg hk, ih ha'.2 hb]
      simp [lwwOf, hk]
  | case4 x la y lb hxy hyx ih =>
    have ha' := List.pairwise_cons.mp ha
    have hb' := List.pairwise_cons.mp hb
    by_cases hk : y.key = k
    · have hz : lwwOf (x :: la) k = (0, 0) := by
        apply lwwOf_absent
        intro e he heq
        rcases List.mem_cons.mp he with h | h
        · rw [h] at heq; rw [hk, heq] at hyx; exact UInt64.lt_irrefl _ hyx
        · have := UInt64.lt_trans hyx (ha'.1 e h)
          rw [heq, hk] at this; exact UInt64.lt_irrefl _ this
      rw [hz]
      simp [lwwOf, hk]
    · rw [lwwOf, if_neg hk, ih ha hb'.2]
      simp [lwwOf, hk]
  | case5 x la y lb hxy hyx ih =>
    have hxe : x.key = y.key := UInt64.le_antisymm (UInt64.not_lt.mp hyx) (UInt64.not_lt.mp hxy)
    have ha' := List.pairwise_cons.mp ha
    have hb' := List.pairwise_cons.mp hb
    by_cases hk : x.key = k
    · have hk' : y.key = k := by rw [← hxe]; exact hk
      simp [lwwOf, lwwJoinElem, hk, hk', maxJoin_toNat]
    · have hk' : ¬ y.key = k := by rw [← hxe]; exact hk
      have hj : ¬ (lwwJoinElem x y).key = k := hk
      rw [lwwOf, if_neg hj, ih ha'.2 hb'.2]
      simp [lwwOf, hk, hk']

/-- Valid layouts are canonical: equal abstract states, equal records. -/
theorem lwwOf_inj (la lb : List LwwElem) (ha : LwwValid la) (hb : LwwValid lb)
    (h : lwwOf la = lwwOf lb) : la = lb := by
  have half : ∀ (l₁ l₂ : List LwwElem), LwwValid l₁ → LwwValid l₂ → lwwOf l₁ = lwwOf l₂ →
      ∀ e, e ∈ l₁ → e ∈ l₂ := by
    intro l₁ l₂ h₁ h₂ heq e he
    have hv := lwwOf_mem l₁ h₁.sorted e he
    rw [heq] at hv
    have hne : lwwOf l₂ e.key ≠ (0, 0) := by
      rw [hv]
      intro hz
      have h1 : e.add.toNat = 0 := congrArg Prod.fst hz
      have h2 : e.rm.toNat = 0 := congrArg Prod.snd hz
      rcases h₁.live e he with h | h
      · exact h (UInt64.toNat.inj h1)
      · exact h (UInt64.toNat.inj h2)
    obtain ⟨e', he', hk, hv'⟩ := lwwOf_found l₂ e.key hne
    rw [hv] at hv'
    have h1 : e.add = e'.add := UInt64.toNat.inj (congrArg Prod.fst hv')
    have h2 : e.rm = e'.rm := UInt64.toNat.inj (congrArg Prod.snd hv')
    have : e = e' := by
      cases e; cases e'; simp only [LwwElem.mk.injEq]; exact ⟨hk.symm, h1, h2⟩
    rw [this]; exact he'
  exact Sorted.ext (fun x y : LwwElem => x.key < y.key) (fun a => UInt64.lt_irrefl a.key)
    (fun _ _ _ => UInt64.lt_trans) la lb ha.sorted hb.sorted
    (fun e => ⟨half la lb ha hb h e, half lb la hb ha h.symm e⟩)

theorem lwwUnion_comm (la lb : List LwwElem) (ha : LwwValid la) (hb : LwwValid lb) :
    lwwUnion la lb = lwwUnion lb la := by
  apply lwwOf_inj _ _ (lwwUnion_valid la lb ha hb) (lwwUnion_valid lb la hb ha)
  rw [lwwUnion_refines _ _ ha.sorted hb.sorted, lwwUnion_refines _ _ hb.sorted ha.sorted,
    (lwwSetLattice UInt64).comm]

theorem lwwUnion_assoc (la lb lc : List LwwElem) (ha : LwwValid la) (hb : LwwValid lb)
    (hc : LwwValid lc) : lwwUnion (lwwUnion la lb) lc = lwwUnion la (lwwUnion lb lc) := by
  have hab := lwwUnion_valid la lb ha hb
  have hbc := lwwUnion_valid lb lc hb hc
  apply lwwOf_inj _ _ (lwwUnion_valid _ _ hab hc) (lwwUnion_valid _ _ ha hbc)
  rw [lwwUnion_refines _ _ hab.sorted hc.sorted, lwwUnion_refines _ _ ha.sorted hb.sorted,
    lwwUnion_refines _ _ ha.sorted hbc.sorted, lwwUnion_refines _ _ hb.sorted hc.sorted,
    (lwwSetLattice UInt64).assoc]

theorem lwwUnion_idem (la : List LwwElem) (ha : LwwValid la) : lwwUnion la la = la := by
  apply lwwOf_inj _ _ (lwwUnion_valid la la ha ha) ha
  rw [lwwUnion_refines _ _ ha.sorted ha.sorted, (lwwSetLattice UInt64).idem]

/-- **The extracted LWW-Element-Set merge is a join-semilattice on valid
states**: by `lwwset_merge_spec` the live prefix `lwwset_merge` leaves is
`lwwUnion` of its sources, so `Semilattice.converges` applies to it. -/
def lwwMergeLattice : Semilattice { l : List LwwElem // LwwValid l } where
  join := fun x y => ⟨lwwUnion x.1 y.1, lwwUnion_valid x.1 y.1 x.2 y.2⟩
  comm := fun x y => Subtype.ext (lwwUnion_comm x.1 y.1 x.2 y.2)
  assoc := fun x y z => Subtype.ext (lwwUnion_assoc x.1 y.1 z.1 x.2 y.2 z.2)
  idem := fun x => Subtype.ext (lwwUnion_idem x.1 x.2)

/-- **`lwwset_merge` refines the model.** For valid sources that fit, with
the lengths inside the 32-bit span range and fuel above the two source
lengths, the extracted merge returns `Ok n`; the first `n` records of the
destination are a valid layout denoting the join of `lwwSetLattice` — per
key the greatest add and remove timestamps — and the rest of the destination
is as it was. -/
theorem lwwset_merge_refines (dst a b : Array LwwElem) (hd : dst.size < 2 ^ 32)
    (ha : a.size < 2 ^ 32) (hb : b.size < 2 ^ 32) (va : LwwValid a.toList) (vb : LwwValid b.toList)
    (hcap : (lwwUnion a.toList b.toList).length ≤ dst.size)
    (fuel : Nat) (hf : a.size + b.size < fuel) :
    ∃ n out, lwwset_merge dst a b fuel = some (.Ok n, out) ∧ out.size = dst.size ∧
      LwwValid (out.toList.take n.toNat) ∧
      lwwOf (out.toList.take n.toNat) = (lwwSetLattice UInt64).join (lwwOf a.toList) (lwwOf b.toList) ∧
      out.toList.drop n.toNat = dst.toList.drop n.toNat := by
  have hn : ((lwwUnion a.toList b.toList).length.toUInt32).toNat = (lwwUnion a.toList b.toList).length := by
    show (UInt32.ofNat _).toNat = _
    rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨_, _, by rw [lwwset_merge_spec dst a b hd ha hb fuel hf, if_pos hcap],
    splice_size _ _ _ (by omega), ?_, ?_, ?_⟩
  · rw [hn, splice_take]; exact lwwUnion_valid _ _ va vb
  · rw [hn, splice_take]; exact lwwUnion_refines _ _ va.sorted vb.sorted
  · rw [hn, splice_drop]

/-- The capacity hypothesis of `lwwset_merge_refines` holds whenever the
two source lengths together fit. -/
theorem lwwset_merge_fits (dst a b : Array LwwElem) (h : a.size + b.size ≤ dst.size) :
    (lwwUnion a.toList b.toList).length ≤ dst.size := by
  have := lwwUnion_length_le a.toList b.toList
  simp only [Array.length_toList] at this
  omega

/-- **The extracted merge is commutative** on valid states. -/
theorem lwwset_merge_comm (dst a b : Array LwwElem) (hd : dst.size < 2 ^ 32)
    (ha : a.size < 2 ^ 32) (hb : b.size < 2 ^ 32) (va : LwwValid a.toList) (vb : LwwValid b.toList)
    (fuel : Nat) (hf : a.size + b.size < fuel) :
    lwwset_merge dst a b fuel = lwwset_merge dst b a fuel := by
  rw [lwwset_merge_spec dst a b hd ha hb fuel hf, lwwset_merge_spec dst b a hd hb ha fuel (by omega),
    lwwUnion_comm _ _ va vb]

/-- **The extracted merge is idempotent** on valid states. -/
theorem lwwset_merge_idem (dst a : Array LwwElem) (hd : dst.size < 2 ^ 32) (ha : a.size ≤ dst.size)
    (va : LwwValid a.toList) (fuel : Nat) (hf : a.size + a.size < fuel) :
    lwwset_merge dst a a fuel = some (.Ok a.size.toUInt32, splice dst 0 a.toList) := by
  rw [lwwset_merge_spec dst a a hd (by omega) (by omega) fuel hf, lwwUnion_idem _ va,
    if_pos (by simpa using ha)]
  simp

/-- What a successful merge returned: the live prefix is the union. -/
theorem lwwset_merge_ok (dst a b out : Array LwwElem) (n : UInt32) (hd : dst.size < 2 ^ 32)
    (ha : a.size < 2 ^ 32) (hb : b.size < 2 ^ 32) (fuel : Nat) (hf : a.size + b.size < fuel)
    (h : lwwset_merge dst a b fuel = some (.Ok n, out)) :
    out.toList.take n.toNat = lwwUnion a.toList b.toList := by
  rw [lwwset_merge_spec dst a b hd ha hb fuel hf] at h
  split at h
  · rename_i hcap
    have hn : ((lwwUnion a.toList b.toList).length.toUInt32).toNat = (lwwUnion a.toList b.toList).length := by
      show (UInt32.ofNat _).toNat = _
      rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    simp only [Option.some.injEq, Prod.mk.injEq, Result_u32_Error.Ok.injEq] at h
    rw [← h.1, ← h.2, hn, splice_take]
  · simp at h

/-- **The extracted merge is associative** on valid states: when the four
calls succeed, whatever the destinations, the two final live prefixes are
the same records. `x` and `y` are the intermediate states handed on. -/
theorem lwwset_merge_assoc (d₁ d₂ d₃ d₄ a b c x y o₁ o₂ p₁ p₂ : Array LwwElem) (n₁ n₂ m₁ m₂ : UInt32)
    (hd₁ : d₁.size < 2 ^ 32) (hd₂ : d₂.size < 2 ^ 32) (hd₃ : d₃.size < 2 ^ 32) (hd₄ : d₄.size < 2 ^ 32)
    (ha : a.size < 2 ^ 32) (hb : b.size < 2 ^ 32) (hc : c.size < 2 ^ 32)
    (va : LwwValid a.toList) (vb : LwwValid b.toList) (vc : LwwValid c.toList)
    (fuel : Nat) (hf : a.size + b.size + c.size < fuel)
    (h₁ : lwwset_merge d₁ a b fuel = some (.Ok n₁, o₁)) (hx : x.toList = o₁.toList.take n₁.toNat)
    (h₂ : lwwset_merge d₂ x c fuel = some (.Ok n₂, o₂))
    (h₃ : lwwset_merge d₃ b c fuel = some (.Ok m₁, p₁)) (hy : y.toList = p₁.toList.take m₁.toNat)
    (h₄ : lwwset_merge d₄ a y fuel = some (.Ok m₂, p₂)) :
    o₂.toList.take n₂.toNat = p₂.toList.take m₂.toNat := by
  have e₁ := lwwset_merge_ok d₁ a b o₁ n₁ hd₁ ha hb fuel (by omega) h₁
  have e₃ := lwwset_merge_ok d₃ b c p₁ m₁ hd₃ hb hc fuel (by omega) h₃
  rw [e₁] at hx
  rw [e₃] at hy
  have hxl : x.size ≤ a.size + b.size := by
    have := lwwUnion_length_le a.toList b.toList
    rw [← hx] at this; simpa using this
  have hyl : y.size ≤ b.size + c.size := by
    have := lwwUnion_length_le b.toList c.toList
    rw [← hy] at this; simpa using this
  have hxs : x.size < 2 ^ 32 := by
    have := (List.length_take_le n₁.toNat o₁.toList)
    have h2 : x.size = (o₁.toList.take n₁.toNat).length := by rw [e₁, ← hx]; simp
    have h3 := n₁.toNat_lt
    omega
  have hys : y.size < 2 ^ 32 := by
    have := (List.length_take_le m₁.toNat p₁.toList)
    have h2 : y.size = (p₁.toList.take m₁.toNat).length := by rw [e₃, ← hy]; simp
    have h3 := m₁.toNat_lt
    omega
  rw [lwwset_merge_ok d₂ x c o₂ n₂ hd₂ hxs hc fuel (by omega) h₂,
    lwwset_merge_ok d₄ a y p₂ m₂ hd₄ ha hys fuel (by omega) h₄, hx, hy,
    lwwUnion_assoc _ _ _ va vb vc]

/-! ## Dots: packing facts -/

/-- The actor of a packed dot (`dot_actor`). -/
def dotActor (w : UInt64) : UInt32 := (w >>> (48 : UInt64)).toUInt32

/-- The sequence number of a packed dot (`dot_seq`). -/
def dotSeq (w : UInt64) : UInt64 := w &&& DOT_SEQ_MAX

theorem dot_actor_eq (w : UInt64) (fuel : Nat) : dot_actor w fuel = some (dotActor w) := rfl

theorem dot_seq_eq (w : UInt64) (fuel : Nat) : dot_seq w fuel = some (dotSeq w) := rfl

/-- A packed dot is its actor and its sequence number. -/
theorem dot_inj (w w' : UInt64) (ha : dotActor w = dotActor w') (hs : dotSeq w = dotSeq w') :
    w = w' := by
  unfold dotActor dotSeq DOT_SEQ_MAX at *
  bv_decide (config := { timeout := 120 })

/-- Packed dots of one actor are ordered by sequence number. -/
theorem dot_lt_seq (w w' : UInt64) (h : w < w') (ha : dotActor w = dotActor w') :
    dotSeq w < dotSeq w' := by
  unfold dotActor dotSeq DOT_SEQ_MAX at *
  bv_decide (config := { timeout := 120 })

theorem dotSeq_le (w : UInt64) : dotSeq w ≤ DOT_SEQ_MAX := by
  unfold dotSeq DOT_SEQ_MAX
  bv_decide (config := { timeout := 120 })

/-- Every actor below the limit and every sequence number in range is the
dot `dot_pack` builds. -/
theorem dot_pack_fields (actor : UInt32) (seq : UInt64) (ha : actor < DOT_ACTOR_LIMIT)
    (hs : seq ≤ DOT_SEQ_MAX) :
    dotActor ((actor.toUInt64 <<< (48 : UInt64)) ||| seq) = actor ∧
      dotSeq ((actor.toUInt64 <<< (48 : UInt64)) ||| seq) = seq := by
  unfold dotActor dotSeq DOT_SEQ_MAX DOT_ACTOR_LIMIT at *
  constructor <;> bv_decide (config := { timeout := 120 })

/-! ## Dots: the context lookup -/

theorem sorted_getD (items : Array UInt64) (h : items.toList.Pairwise (· < ·)) (p q : Nat)
    (hpq : p < q) (hq : q < items.size) : items.getD p 0 < items.getD q 0 := by
  rw [getD_eq_getElem items p (by omega), getD_eq_getElem items q hq]
  have := List.pairwise_iff_getElem.mp h p q (by simp; omega) (by simpa using hq) hpq
  simpa using this

/-- The binary search of `gset_lower`: everything before the returned
position is below the key, everything from it on is not. -/
theorem gset_lower_loop (items : Array UInt64) (hsz : items.size < 2 ^ 32)
    (hs : items.toList.Pairwise (· < ·)) (key : UInt64) (fuel : Nat) : ∀ (lo hi : UInt32),
    lo.toNat ≤ hi.toNat → hi.toNat ≤ items.size →
    (∀ p, p < lo.toNat → items.getD p 0 < key) →
    (∀ p, hi.toNat ≤ p → p < items.size → key ≤ items.getD p 0) →
    hi.toNat - lo.toNat < fuel →
    ∃ lo' hi', gset_lower.loop1 items key lo hi fuel = some (lo', hi') ∧ lo'.toNat ≤ items.size ∧
      (∀ p, p < lo'.toNat → items.getD p 0 < key) ∧
      (∀ p, lo'.toNat ≤ p → p < items.size → key ≤ items.getD p 0) := by
  induction fuel with
  | zero => intro lo hi _ _ _ _ hf; omega
  | succ fuel ih =>
    intro lo hi hle hhi hbelow habove hf
    unfold gset_lower.loop1
    by_cases hlt : lo.toNat < hi.toNat
    · have hc : decide (lo < hi) = true := decide_eq_true (UInt32.lt_iff_toNat_lt.mpr hlt)
      simp only [hc, ↓reduceIte]
      have hsub : (hi - lo).toNat = hi.toNat - lo.toNat :=
        UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr hle)
      have hmid : (lo + (hi - lo) / 2).toNat = lo.toNat + (hi.toNat - lo.toNat) / 2 := by
        rw [UInt32.toNat_add, UInt32.toNat_div, hsub, show (2 : UInt32).toNat = 2 by decide]
        exact Nat.mod_eq_of_lt (by omega)
      have hm1 : lo.toNat ≤ (lo + (hi - lo) / 2).toNat := by omega
      have hm2 : (lo + (hi - lo) / 2).toNat < hi.toNat := by omega
      by_cases hk : items.getD (lo + (hi - lo) / 2).toNat 0 < key
      · have hc2 : decide (items.getD (lo + (hi - lo) / 2).toNat 0 < key) = true := decide_eq_true hk
        simp only [hc2, ↓reduceIte, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
        have hs1 := toNat_succ (lo + (hi - lo) / 2) (by omega)
        refine ih _ _ (by omega) hhi ?_ habove (by omega)
        intro p hp
        by_cases hpm : p = (lo + (hi - lo) / 2).toNat
        · rw [hpm]; exact hk
        · exact UInt64.lt_trans (sorted_getD items hs p _ (by omega) (by omega)) hk
      · have hc2 : decide (items.getD (lo + (hi - lo) / 2).toNat 0 < key) = false := decide_eq_false hk
        simp only [hc2, Bool.false_eq_true, ↓reduceIte, Option.pure_def, Option.bind_eq_bind,
          Option.bind_some]
        refine ih _ _ hm1 (by omega) hbelow ?_ (by omega)
        intro p hp hps
        by_cases hpm : p = (lo + (hi - lo) / 2).toNat
        · rw [hpm]; exact UInt64.not_lt.mp hk
        · exact UInt64.le_trans (UInt64.not_lt.mp hk)
            (UInt64.le_of_lt (sorted_getD items hs _ p (by omega) hps))
    · have hc : decide (lo < hi) = false :=
        decide_eq_false (fun h => hlt (UInt32.lt_iff_toNat_lt.mp h))
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      refine ⟨lo, hi, rfl, by omega, hbelow, ?_⟩
      intro p hp hps
      exact habove p (by omega) hps

/-- **`gset_contains` decides membership** in a strictly increasing array. -/
theorem gset_contains_spec (items : Array UInt64) (hsz : items.size < 2 ^ 32)
    (hs : items.toList.Pairwise (· < ·)) (key : UInt64) (fuel : Nat) (hf : items.size < fuel) :
    gset_contains items key fuel = some (decide (key ∈ items.toList)) := by
  obtain ⟨lo', hi', heq, hlo, hbelow, habove⟩ :=
    gset_lower_loop items hsz hs key fuel 0 items.size.toUInt32 (by simp)
      (by rw [size_toUInt32 items hsz]; exact Nat.le_refl _) (by simp)
      (by intro p hp hps; rw [size_toUInt32 items hsz] at hp; omega)
      (by rw [size_toUInt32 items hsz]; simpa using hf)
  unfold gset_contains gset_lower
  simp only [Option.bind_eq_bind, heq, Option.bind_some, Option.pure_def, Option.some.injEq]
  by_cases hin : lo'.toNat < items.size
  · have hc : decide (lo' < items.size.toUInt32) = true :=
      decide_eq_true ((lt_size_iff items hsz lo').mpr hin)
    rw [hc, Bool.true_and]
    by_cases he : items.getD lo'.toNat 0 = key
    · have hmem : key ∈ items.toList := by
        rw [← he, getD_eq_getElem items _ hin]
        simp
      rw [decide_eq_true hmem, beq_iff_eq]; exact he
    · have hnot : ¬ key ∈ items.toList := by
        intro hmem
        obtain ⟨p, hp, hpe⟩ := List.getElem_of_mem hmem
        have hp' : p < items.size := by simpa using hp
        have hpe' : items.getD p 0 = key := by rw [getD_eq_getElem items p hp']; simpa using hpe
        have h1 : ¬ p < lo'.toNat := fun h => by
          have := hbelow p h; rw [hpe'] at this; exact UInt64.lt_irrefl _ this
        have h2 : p ≠ lo'.toNat := fun h => he (h ▸ hpe')
        have h3 := sorted_getD items hs lo'.toNat p (by omega) hp'
        rw [hpe'] at h3
        exact UInt64.lt_irrefl _ (UInt64.lt_of_lt_of_le h3 (habove lo'.toNat (Nat.le_refl _) hin))
      rw [decide_eq_false hnot]; exact beq_false_of_ne he
  · have hc : decide (lo' < items.size.toUInt32) = false :=
      decide_eq_false (fun h => hin ((lt_size_iff items hsz lo').mp h))
    rw [hc, Bool.false_and]
    have hnot : ¬ key ∈ items.toList := by
      intro hmem
      obtain ⟨p, hp, hpe⟩ := List.getElem_of_mem hmem
      have hp' : p < items.size := by simpa using hp
      have hpe' : items.getD p 0 = key := by rw [getD_eq_getElem items p hp']; simpa using hpe
      have := hbelow p (by omega); rw [hpe'] at this; exact UInt64.lt_irrefl _ this
    simp [hnot]

/-- The dots a context holds, in the package's representation: covered by
the vector, or listed in the cloud. -/
def ctxHas (vv : Array UInt64) (cl : List UInt64) (w : UInt64) : Prop :=
  ((dotActor w).toNat < vv.size ∧ dotSeq w ≤ vv.getD (dotActor w).toNat 0) ∨ w ∈ cl

instance (vv : Array UInt64) (cl : List UInt64) (w : UInt64) : Decidable (ctxHas vv cl w) := by
  unfold ctxHas; infer_instance

/-- **`ctx_contains` decides `ctxHas`** for a strictly increasing cloud. -/
theorem ctx_contains_spec (vv cloud : Array UInt64) (hv : vv.size < 2 ^ 32)
    (hc : cloud.size < 2 ^ 32) (hs : cloud.toList.Pairwise (· < ·)) (w : UInt64) (fuel : Nat)
    (hf : cloud.size < fuel) :
    ctx_contains vv cloud w fuel = some (decide (ctxHas vv cloud.toList w)) := by
  unfold ctx_contains
  simp only [dot_actor_eq, dot_seq_eq, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  by_cases hcov : (dotActor w).toNat < vv.size ∧ dotSeq w ≤ vv.getD (dotActor w).toNat 0
  · have h1 : decide (dotActor w < vv.size.toUInt32) = true :=
      decide_eq_true ((lt_size_iff vv hv _).mpr hcov.1)
    have h2 : decide (dotSeq w ≤ vv.getD (dotActor w).toNat 0) = true := decide_eq_true hcov.2
    have h3 : ctxHas vv cloud.toList w := Or.inl hcov
    simp only [h1, h2, Bool.and_self, ↓reduceIte, decide_eq_true h3]
  · have h12 : (decide (dotActor w < vv.size.toUInt32) &&
        decide (dotSeq w ≤ vv.getD (dotActor w).toNat 0)) = false := by
      rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not, lt_size_iff vv hv]
      by_cases h : (dotActor w).toNat < vv.size
      · exact Or.inr (fun h' => hcov ⟨h, h'⟩)
      · exact Or.inl h
    have hiff : ctxHas vv cloud.toList w ↔ w ∈ cloud.toList := by
      unfold ctxHas
      constructor
      · rintro (h | h)
        · exact absurd h hcov
        · exact h
      · exact Or.inr
    simp only [h12, Bool.false_eq_true, ↓reduceIte]
    by_cases hz : cloud.size = 0
    · have hne : (cloud.size.toUInt32 != 0) = false := by rw [hz]; rfl
      have hnot : ¬ w ∈ cloud.toList := by
        have : cloud.toList = [] := by
          apply List.eq_nil_of_length_eq_zero; simpa using hz
        rw [this]; simp
      simp [hne, hiff, hnot]
    · have hne : (cloud.size.toUInt32 != 0) = true := by
        rw [bne_iff_ne]
        intro h
        have := size_toUInt32 cloud hc
        rw [h] at this
        exact hz this.symm
      simp only [hne, ↓reduceIte, gset_contains_spec cloud hc hs w fuel hf, Option.some.injEq]
      exact decide_eq_decide.mpr hiff.symm

/-! ## Dots: the entry join -/

/-- The order of the entry layout: by key, then by dot (`dotted_less`). -/
def dottedLess (x y : Dotted) : Bool :=
  decide (x.key < y.key) || (x.key == y.key && decide (x.dot < y.dot))

theorem dotted_less_eq (x y : Dotted) (fuel : Nat) : dotted_less x y fuel = some (dottedLess x y) :=
  rfl

/-- The entry join of two sorted entry lists as the loops of
`dots_join_into` compute it. `ca` and `cb` say whether the context of the
first and of the second state contains a dot: an entry both lists hold is
kept, an entry one list holds is kept unless the other context contains its
dot. -/
def dotsJoin (ca cb : UInt64 → Bool) : List Dotted → List Dotted → List Dotted
  | [], lb => lb.filter (fun y => !ca y.dot)
  | x :: la, [] => (x :: la).filter (fun x => !cb x.dot)
  | x :: la, y :: lb =>
    if dottedLess x y then
      if cb x.dot then dotsJoin ca cb la (y :: lb) else x :: dotsJoin ca cb la (y :: lb)
    else if dottedLess y x then
      if ca y.dot then dotsJoin ca cb (x :: la) lb else y :: dotsJoin ca cb (x :: la) lb
    else x :: dotsJoin ca cb la lb
termination_by la lb => la.length + lb.length

theorem dotsJoin_nil_right (ca cb : UInt64 → Bool) (la : List Dotted) :
    dotsJoin ca cb la [] = la.filter (fun x => !cb x.dot) := by
  cases la <;> simp [dotsJoin]

theorem dotsJoin_length_le (ca cb : UInt64 → Bool) (la lb : List Dotted) :
    (dotsJoin ca cb la lb).length ≤ la.length + lb.length := by
  fun_induction dotsJoin ca cb la lb with
  | case1 lb => have := List.length_filter_le (fun y : Dotted => !ca y.dot) lb; simp; omega
  | case2 x la =>
    have := List.length_filter_le (fun y : Dotted => !cb y.dot) (x :: la)
    simp only [List.length_cons, List.length_nil] at this ⊢; omega
  | case3 => simp_all; omega
  | case4 => simp_all; omega
  | case5 => simp_all; omega
  | case6 => simp_all; omega
  | case7 => simp_all; omega

/-- The first loop of `dots_join_into`. `ca` and `cb` are what the two
context lookups return, for every fuel from `F` on. -/
theorem dots_join_loop1 (a b : Array Dotted) (a_vv a_cloud b_vv b_cloud : Array UInt64)
    (ca cb : UInt64 → Bool) (F : Nat)
    (hca : ∀ f, F ≤ f → ∀ w, ctx_contains a_vv a_cloud w f = some (ca w))
    (hcb : ∀ f, F ≤ f → ∀ w, ctx_contains b_vv b_cloud w f = some (cb w))
    (ha : a.size < 2 ^ 32) (hb : b.size < 2 ^ 32)
    (fuel : Nat) : ∀ (dst : Array Dotted) (i j k : UInt32),
    i.toNat ≤ a.size → j.toNat ≤ b.size → dst.size < 2 ^ 32 →
    k.toNat + (dotsJoin ca cb (a.toList.drop i.toNat) (b.toList.drop j.toNat)).length ≤ dst.size →
    F + (a.size - i.toNat) + (b.size - j.toNat) < fuel →
    ∃ dst' i' j' k', dots_join_into.loop1 dst a a_vv a_cloud b b_vv b_cloud i j k fuel =
        some (dst', i', j', k') ∧
      i'.toNat ≤ a.size ∧ j'.toNat ≤ b.size ∧ (i'.toNat = a.size ∨ j'.toNat = b.size) ∧
      dst'.size = dst.size ∧
      k'.toNat + ((a.toList.drop i'.toNat).filter (fun x => !cb x.dot)).length +
          ((b.toList.drop j'.toNat).filter (fun y => !ca y.dot)).length =
        k.toNat + (dotsJoin ca cb (a.toList.drop i.toNat) (b.toList.drop j.toNat)).length ∧
      splice dst' k'.toNat ((a.toList.drop i'.toNat).filter (fun x => !cb x.dot) ++
          (b.toList.drop j'.toNat).filter (fun y => !ca y.dot)) =
        splice dst k.toNat (dotsJoin ca cb (a.toList.drop i.toNat) (b.toList.drop j.toNat)) := by
  induction fuel with
  | zero => intro dst i j k _ _ _ _ hf; omega
  | succ fuel ih =>
    intro dst i j k hi hj hd hcap hf
    unfold dots_join_into.loop1
    by_cases hc : i.toNat < a.size ∧ j.toNat < b.size
    · obtain ⟨hia, hjb⟩ := hc
      have hc1 : decide (i < a.size.toUInt32) = true := decide_eq_true ((lt_size_iff a ha i).mpr hia)
      have hc2 : decide (j < b.size.toUInt32) = true := decide_eq_true ((lt_size_iff b hb j).mpr hjb)
      have hF : F ≤ fuel := by omega
      simp only [hc1, hc2, Bool.and_self, ↓reduceIte, dotted_less_eq, Option.bind_eq_bind,
        Option.bind_some, Option.pure_def, hca fuel hF, hcb fuel hF]
      have ea := drop_cons_getD a i.toNat default hia
      have eb := drop_cons_getD b j.toNat default hjb
      have hi1 := toNat_succ i (by omega)
      have hj1 := toNat_succ j (by omega)
      -- One step that stores `w`, and one step that stores nothing.
      have key : ∀ (w : Dotted) (i2 j2 : UInt32), i2.toNat ≤ a.size → j2.toNat ≤ b.size →
          dotsJoin ca cb (a.toList.drop i.toNat) (b.toList.drop j.toNat) =
            w :: dotsJoin ca cb (a.toList.drop i2.toNat) (b.toList.drop j2.toNat) →
          F + (a.size - i2.toNat) + (b.size - j2.toNat) < fuel →
          ∃ dst' i' j' k', dots_join_into.loop1 (dst.setIfInBounds k.toNat w) a a_vv a_cloud b b_vv
              b_cloud i2 j2 (k + 1) fuel = some (dst', i', j', k') ∧
            i'.toNat ≤ a.size ∧ j'.toNat ≤ b.size ∧ (i'.toNat = a.size ∨ j'.toNat = b.size) ∧
            dst'.size = dst.size ∧
            k'.toNat + ((a.toList.drop i'.toNat).filter (fun x => !cb x.dot)).length +
                ((b.toList.drop j'.toNat).filter (fun y => !ca y.dot)).length =
              k.toNat + (dotsJoin ca cb (a.toList.drop i.toNat) (b.toList.drop j.toNat)).length ∧
            splice dst' k'.toNat ((a.toList.drop i'.toNat).filter (fun x => !cb x.dot) ++
                (b.toList.drop j'.toNat).filter (fun y => !ca y.dot)) =
              splice dst k.toNat (dotsJoin ca cb (a.toList.drop i.toNat) (b.toList.drop j.toNat)) := by
        intro w i2 j2 hi2 hj2 hu hm
        rw [hu] at hcap ⊢
        simp only [List.length_cons] at hcap ⊢
        have hk1 := toNat_succ k (by omega)
        obtain ⟨dst', i', j', k', heq, h1, h2, h3, h4, h5, h6⟩ :=
          ih (dst.setIfInBounds k.toNat w) i2 j2 (k + 1) hi2 hj2
            (by rw [Array.size_setIfInBounds]; exact hd)
            (by rw [Array.size_setIfInBounds, hk1]; omega) hm
        rw [hk1] at h5 h6
        rw [Array.size_setIfInBounds] at h4
        refine ⟨dst', i', j', k', heq, h1, h2, h3, h4, by omega, ?_⟩
        rw [h6, splice_cons dst k.toNat w _ (by omega)]
      have key0 : ∀ (i2 j2 : UInt32), i2.toNat ≤ a.size → j2.toNat ≤ b.size →
          dotsJoin ca cb (a.toList.drop i.toNat) (b.toList.drop j.toNat) =
            dotsJoin ca cb (a.toList.drop i2.toNat) (b.toList.drop j2.toNat) →
          F + (a.size - i2.toNat) + (b.size - j2.toNat) < fuel →
          ∃ dst' i' j' k', dots_join_into.loop1 dst a a_vv a_cloud b b_vv
              b_cloud i2 j2 k fuel = some (dst', i', j', k') ∧
            i'.toNat ≤ a.size ∧ j'.toNat ≤ b.size ∧ (i'.toNat = a.size ∨ j'.toNat = b.size) ∧
            dst'.size = dst.size ∧
            k'.toNat + ((a.toList.drop i'.toNat).filter (fun x => !cb x.dot)).length +
                ((b.toList.drop j'.toNat).filter (fun y => !ca y.dot)).length =
              k.toNat + (dotsJoin ca cb (a.toList.drop i.toNat) (b.toList.drop j.toNat)).length ∧
            splice dst' k'.toNat ((a.toList.drop i'.toNat).filter (fun x => !cb x.dot) ++
                (b.toList.drop j'.toNat).filter (fun y => !ca y.dot)) =
              splice dst k.toNat (dotsJoin ca cb (a.toList.drop i.toNat) (b.toList.drop j.toNat)) := by
        intro i2 j2 hi2 hj2 hu hm
        rw [hu] at hcap ⊢
        exact ih dst i2 j2 k hi2 hj2 hd hcap hm
      have hcc := dotsJoin.eq_3 ca cb (a.getD i.toNat default) (a.toList.drop (i.toNat + 1))
        (b.getD j.toNat default) (b.toList.drop (j.toNat + 1))
      rw [← ea, ← eb] at hcc
      by_cases hxy : dottedLess (a.getD i.toNat default) (b.getD j.toNat default) = true
      · by_cases hcov : cb (a.getD i.toNat default).dot = true
        · simp only [hxy, hcov, ↓reduceIte, Bool.not_true, Bool.false_eq_true, Option.bind_some]
          refine key0 (i + 1) j (by omega) hj ?_ (by omega)
          rw [hcc, if_pos hxy, if_pos hcov, hi1]
        · have hcov' : cb (a.getD i.toNat default).dot = false := by simpa using hcov
          simp only [hxy, hcov', ↓reduceIte, Bool.not_false, Option.bind_some]
          refine key _ (i + 1) j (by omega) hj ?_ (by omega)
          rw [hcc, if_pos hxy, if_neg hcov, hi1]
      · have hxy' : dottedLess (a.getD i.toNat default) (b.getD j.toNat default) = false := by
          simpa using hxy
        by_cases hyx : dottedLess (b.getD j.toNat default) (a.getD i.toNat default) = true
        · by_cases hcov : ca (b.getD j.toNat default).dot = true
          · simp only [hxy', hyx, hcov, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
              Option.bind_some]
            refine key0 i (j + 1) hi (by omega) ?_ (by omega)
            rw [hcc, if_neg hxy, if_pos hyx, if_pos hcov, hj1]
          · have hcov' : ca (b.getD j.toNat default).dot = false := by simpa using hcov
            simp only [hxy', hyx, hcov', ↓reduceIte, Bool.not_false, Bool.false_eq_true,
              Option.bind_some]
            refine key _ i (j + 1) hi (by omega) ?_ (by omega)
            rw [hcc, if_neg hxy, if_pos hyx, if_neg hcov, hj1]
        · have hyx' : dottedLess (b.getD j.toNat default) (a.getD i.toNat default) = false := by
            simpa using hyx
          simp only [hxy', hyx', ↓reduceIte, Bool.false_eq_true, Option.bind_some]
          refine key _ (i + 1) (j + 1) (by omega) (by omega) ?_ (by omega)
          rw [hcc, if_neg hxy, if_neg hyx, hi1, hj1]
    · have hc' : (decide (i < a.size.toUInt32) && decide (j < b.size.toUInt32)) = false := by
        rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not,
          lt_size_iff a ha, lt_size_iff b hb]
        omega
      simp only [hc', Bool.false_eq_true, ↓reduceIte]
      refine ⟨dst, i, j, k, rfl, hi, hj, by omega, rfl, ?_, ?_⟩
      · by_cases hia : i.toNat = a.size
        · rw [drop_size a i.toNat (by omega)]
          simp [dotsJoin]
        · rw [drop_size b j.toNat (by omega), dotsJoin_nil_right]
          simp
      · by_cases hia : i.toNat = a.size
        · rw [drop_size a i.toNat (by omega)]
          simp [dotsJoin]
        · rw [drop_size b j.toNat (by omega), dotsJoin_nil_right]
          simp

/-- The second loop of `dots_join_into` stores the entries left of `a`
whose dots the other context does not contain. -/
theorem dots_join_loop2 (a : Array Dotted) (b_vv b_cloud : Array UInt64) (cb : UInt64 → Bool)
    (F : Nat) (hcb : ∀ f, F ≤ f → ∀ w, ctx_contains b_vv b_cloud w f = some (cb w))
    (ha : a.size < 2 ^ 32) (fuel : Nat) : ∀ (dst : Array Dotted) (i k : UInt32),
    i.toNat ≤ a.size → dst.size < 2 ^ 32 →
    k.toNat + ((a.toList.drop i.toNat).filter (fun x => !cb x.dot)).length ≤ dst.size →
    F + (a.size - i.toNat) < fuel →
    ∃ i' k', dots_join_into.loop2 dst a b_vv b_cloud i k fuel =
        some (splice dst k.toNat ((a.toList.drop i.toNat).filter (fun x => !cb x.dot)), i', k') ∧
      k'.toNat = k.toNat + ((a.toList.drop i.toNat).filter (fun x => !cb x.dot)).length := by
  induction fuel with
  | zero => intro dst i k _ _ _ hf; omega
  | succ fuel ih =>
    intro dst i k hi hd hcap hf
    unfold dots_join_into.loop2
    by_cases hia : i.toNat < a.size
    · have hc1 : decide (i < a.size.toUInt32) = true := decide_eq_true ((lt_size_iff a ha i).mpr hia)
      have hF : F ≤ fuel := by omega
      simp only [hc1, ↓reduceIte, Option.bind_eq_bind, hcb fuel hF, Option.bind_some, Option.pure_def]
      have hi1 := toNat_succ i (by omega)
      have ea := drop_cons_getD a i.toNat default hia
      rw [ea, List.filter_cons] at hcap ⊢
      by_cases hcov : cb (a.getD i.toNat default).dot = true
      · simp only [hcov, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.bind_some] at hcap ⊢
        have := ih dst (i + 1) k (by omega) hd (by rw [hi1]; exact hcap) (by omega)
        rw [hi1] at this
        exact this
      · have hcov' : cb (a.getD i.toNat default).dot = false := by simpa using hcov
        simp only [hcov', Bool.not_false, ↓reduceIte, Option.bind_some, List.length_cons] at hcap ⊢
        have hk1 := toNat_succ k (by omega)
        obtain ⟨i', k', heq, hk'⟩ := ih (dst.setIfInBounds k.toNat (a.getD i.toNat default)) (i + 1)
          (k + 1) (by omega) (by rw [Array.size_setIfInBounds]; exact hd)
          (by rw [Array.size_setIfInBounds, hk1, hi1]; omega) (by omega)
        rw [hk1, hi1, splice_cons dst k.toNat _ _ (by omega)] at heq
        exact ⟨i', k', heq, by rw [hk', hk1, hi1]; omega⟩
    · have hc1 : decide (i < a.size.toUInt32) = false :=
        decide_eq_false (fun h => hia ((lt_size_iff a ha i).mp h))
      simp only [hc1, Bool.false_eq_true, ↓reduceIte]
      refine ⟨i, k, ?_, by rw [drop_size a i.toNat (by omega)]; simp⟩
      rw [drop_size a i.toNat (by omega), List.filter_nil, splice_nil]
      rfl

/-- The third loop is the second, on the other source and context. -/
theorem dots_join_loop3_eq (fuel : Nat) : ∀ (dst b : Array Dotted) (a_vv a_cloud : Array UInt64)
    (j k : UInt32), dots_join_into.loop3 dst a_vv a_cloud b j k fuel =
      dots_join_into.loop2 dst b a_vv a_cloud j k fuel := by
  induction fuel with
  | zero => intro dst b a_vv a_cloud j k; rfl
  | succ fuel ih =>
    intro dst b a_vv a_cloud j k
    unfold dots_join_into.loop3 dots_join_into.loop2
    simp only [ih]

/-- **`dots_join_into` stores the entry join** and returns its length, when
it fits. -/
theorem dots_join_into_spec (dst a b : Array Dotted) (a_vv a_cloud b_vv b_cloud : Array UInt64)
    (ca cb : UInt64 → Bool) (F : Nat)
    (hca : ∀ f, F ≤ f → ∀ w, ctx_contains a_vv a_cloud w f = some (ca w))
    (hcb : ∀ f, F ≤ f → ∀ w, ctx_contains b_vv b_cloud w f = some (cb w))
    (hd : dst.size < 2 ^ 32) (ha : a.size < 2 ^ 32) (hb : b.size < 2 ^ 32)
    (hcap : (dotsJoin ca cb a.toList b.toList).length ≤ dst.size)
    (fuel : Nat) (hf : F + a.size + b.size < fuel) :
    dots_join_into dst a a_vv a_cloud b b_vv b_cloud fuel =
      some ((dotsJoin ca cb a.toList b.toList).length.toUInt32,
        splice dst 0 (dotsJoin ca cb a.toList b.toList)) := by
  obtain ⟨d1, i1, j1, k1, e1, hi1, hj1, hor, hs1, hk1, hsp1⟩ :=
    dots_join_loop1 a b a_vv a_cloud b_vv b_cloud ca cb F hca hcb ha hb fuel dst 0 0 0 (by simp)
      (by simp) hd (by simpa using hcap) (by simp; omega)
  simp only [UInt32.toNat_zero, List.drop_zero, Nat.zero_add] at hk1 hsp1
  obtain ⟨i2, k2, e2, hk2⟩ := dots_join_loop2 a b_vv b_cloud cb F hcb ha fuel d1 i1 k1 hi1 (by omega)
    (by omega) (by omega)
  have hs2 : (splice d1 k1.toNat ((a.toList.drop i1.toNat).filter (fun x => !cb x.dot))).size = d1.size :=
    splice_size _ _ _ (by omega)
  obtain ⟨j3, k3, e3, hk3⟩ := dots_join_loop2 b a_vv a_cloud ca F hca hb fuel
    (splice d1 k1.toNat ((a.toList.drop i1.toNat).filter (fun x => !cb x.dot))) j1 k2 hj1 (by omega)
    (by omega) (by omega)
  have hout : splice (splice d1 k1.toNat ((a.toList.drop i1.toNat).filter (fun x => !cb x.dot)))
      k2.toNat ((b.toList.drop j1.toNat).filter (fun y => !ca y.dot))
      = splice dst 0 (dotsJoin ca cb a.toList b.toList) := by
    rw [hk2, splice_append _ _ _ _ (by omega), hsp1]
  have hk : k3 = (dotsJoin ca cb a.toList b.toList).length.toUInt32 := by
    apply UInt32.toNat.inj
    rw [hk3, hk2]
    show _ = (UInt32.ofNat _).toNat
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    omega
  unfold dots_join_into
  simp only [Option.bind_eq_bind, e1, Option.bind_some, e2, dots_join_loop3_eq, e3, hout, hk]
  rfl

/-! ## Dots: the vector join and the compaction -/

/-- The loop of `causal_frontier_join_into`: positions from `i` to `n`
become the pointwise maximum of the sources. -/
theorem frontier_join_loop (left right : Array UInt64) (n : UInt32) (fuel : Nat) :
    ∀ (dst : Array UInt64) (i : UInt32),
    dst.size < 2 ^ 32 → n.toNat ≤ dst.size → i.toNat ≤ n.toNat → n.toNat - i.toNat < fuel →
    ∃ dst' i', causal_frontier_join_into.loop1 dst left right n i fuel = some (dst', i') ∧
      dst'.size = dst.size ∧
      ∀ k, dst'.getD k 0 =
        if i.toNat ≤ k ∧ k < n.toNat then maxJoin (left.getD k 0) (right.getD k 0) else dst.getD k 0 := by
  induction fuel with
  | zero => intro dst i _ _ _ hf; omega
  | succ fuel ih =>
    intro dst i hsmall hn hi hf
    unfold causal_frontier_join_into.loop1
    by_cases hlt : i.toNat < n.toNat
    · have hc : decide (i < n) = true := decide_eq_true (UInt32.lt_iff_toNat_lt.mpr hlt)
      simp only [hc, ↓reduceIte]
      have hi1 := toNat_succ i (by omega)
      have hstep : (if decide (left.getD i.toNat 0 < right.getD i.toNat 0) = true
          then right.getD i.toNat 0 else left.getD i.toNat 0) =
          maxJoin (left.getD i.toNat 0) (right.getD i.toNat 0) := by
        simp [maxJoin]
      rw [hstep]
      obtain ⟨dst', i', heq, hsize, hread⟩ :=
        ih (dst.setIfInBounds i.toNat (maxJoin (left.getD i.toNat 0) (right.getD i.toNat 0))) (i + 1)
          (by rw [Array.size_setIfInBounds]; exact hsmall)
          (by rw [Array.size_setIfInBounds]; exact hn)
          (by omega) (by omega)
      refine ⟨dst', i', heq, by rw [hsize, Array.size_setIfInBounds], ?_⟩
      intro k
      rw [hread k, hi1, getD_setIfInBounds]
      by_cases hk : i.toNat = k
      · subst hk
        rw [if_neg (by omega), if_pos ⟨rfl, by omega⟩, if_pos ⟨Nat.le_refl _, hlt⟩]
      · by_cases hk2 : i.toNat + 1 ≤ k ∧ k < n.toNat
        · rw [if_pos hk2, if_pos (by omega)]
        · rw [if_neg hk2, if_neg (by omega), if_neg (by omega)]
    · have hc : decide (i < n) = false :=
        decide_eq_false (fun h => hlt (UInt32.lt_iff_toNat_lt.mp h))
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      refine ⟨dst, i, rfl, rfl, ?_⟩
      intro k
      rw [if_neg (by omega)]

/-- **`causal_frontier_join_into` stores the pointwise maximum** of two
vectors of the destination's length. -/
theorem frontier_join_into_spec (dst left right : Array UInt64) (hsmall : dst.size < 2 ^ 32)
    (hl : left.size = dst.size) (hr : right.size = dst.size) (fuel : Nat) (hf : dst.size < fuel) :
    causal_frontier_join_into dst left right fuel =
      some (.Ok left.size.toUInt32, vvJoin left right) := by
  have hn : (left.size.toUInt32).toNat = dst.size := by rw [hl]; exact size_toUInt32 dst hsmall
  obtain ⟨dst', i', heq, hsize', hread⟩ :=
    frontier_join_loop left right left.size.toUInt32 fuel dst 0 hsmall (by omega) (by simp)
      (by rw [hn]; simpa using hf)
  have hout : dst' = vvJoin left right := by
    apply ext_getD (by rw [hsize', vvJoin_size, hl])
    intro k hk
    rw [hread k, vvJoin_getD left right k (by omega), hn]
    simp; omega
  rw [hl] at heq
  unfold causal_frontier_join_into
  simp only [hl, hr, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    Option.bind_eq_bind, heq, Option.bind_some, Option.pure_def, hout]

/-- The compaction of a context as `ctx_compact` performs it, one cloud dot
after another: a dot the vector covers is dropped, a dot that directly
extends the vector advances it and is dropped, any other dot is kept. -/
def compactL : Array UInt64 → List UInt64 → Array UInt64 × List UInt64
  | vv, [] => (vv, [])
  | vv, d :: l =>
    if (dotActor d).toNat < vv.size then
      if dotSeq d ≤ vv.getD (dotActor d).toNat 0 then compactL vv l
      else if dotSeq d - vv.getD (dotActor d).toNat 0 = 1 then
        compactL (vv.setIfInBounds (dotActor d).toNat (dotSeq d)) l
      else ((compactL vv l).1, d :: (compactL vv l).2)
    else ((compactL vv l).1, d :: (compactL vv l).2)

theorem take_set_succ {α : Type} (d : α) : ∀ (l : List α) (w : Nat), w < l.length →
    (l.set w d).take (w + 1) = l.take w ++ [d] := by
  intro l
  induction l with
  | nil => intro w hw; simp at hw
  | cons y l ih =>
    intro w hw
    cases w with
    | zero => simp
    | succ w =>
      have := ih w (by simpa using hw)
      simp [this]

theorem drop_set_lt {α : Type} (d : α) : ∀ (l : List α) (w n : Nat), w < n →
    (l.set w d).drop n = l.drop n := by
  intro l
  induction l with
  | nil => intro w n _; simp
  | cons y l ih =>
    intro w n hwn
    cases n with
    | zero => omega
    | succ n =>
      cases w with
      | zero => simp
      | succ w => simp [ih w n (by omega)]

/-- The loop of `ctx_compact`: the vector becomes `compactL`'s, and the
kept dots are appended to what was already written. -/
theorem ctx_compact_loop (count : UInt32) (fuel : Nat) :
    ∀ (vv cloud : Array UInt64) (r w : UInt32) (P : List UInt64),
    vv.size < 2 ^ 32 → cloud.size < 2 ^ 32 → w.toNat ≤ r.toNat → r.toNat ≤ count.toNat →
    count.toNat ≤ cloud.size → cloud.toList.take w.toNat = P → count.toNat - r.toNat < fuel →
    ∃ cloud' r' w', ctx_compact.loop1 vv cloud count r w fuel =
        some ((compactL vv ((cloud.toList.drop r.toNat).take (count.toNat - r.toNat))).1, cloud', r', w') ∧
      cloud'.size = cloud.size ∧
      w'.toNat = w.toNat +
        (compactL vv ((cloud.toList.drop r.toNat).take (count.toNat - r.toNat))).2.length ∧
      cloud'.toList.take w'.toNat =
        P ++ (compactL vv ((cloud.toList.drop r.toNat).take (count.toNat - r.toNat))).2 := by
  induction fuel with
  | zero => intro vv cloud r w P _ _ _ _ _ _ hf; omega
  | succ fuel ih =>
    intro vv cloud r w P hv hcl hwr hrc hcs hP hf
    unfold ctx_compact.loop1
    by_cases hlt : r.toNat < count.toNat
    · have hc : decide (r < count) = true := decide_eq_true (UInt32.lt_iff_toNat_lt.mpr hlt)
      have hr1 := toNat_succ r (by omega)
      have hR : (cloud.toList.drop r.toNat).take (count.toNat - r.toNat) =
          cloud.getD r.toNat 0 ::
            (cloud.toList.drop (r.toNat + 1)).take (count.toNat - (r.toNat + 1)) := by
        rw [drop_cons_getD cloud r.toNat 0 (by omega),
          show count.toNat - r.toNat = (count.toNat - (r.toNat + 1)) + 1 by omega, List.take_succ_cons]
      rw [hR]
      simp only [hc, ↓reduceIte, dot_actor_eq, dot_seq_eq, Option.bind_eq_bind, Option.bind_some,
        Option.pure_def]
      -- A step that keeps the dot.
      have keep : ∃ cloud' r' w', ctx_compact.loop1 vv
            (cloud.setIfInBounds w.toNat (cloud.getD r.toNat 0)) count (r + 1) (w + 1) fuel =
            some ((compactL vv ((cloud.toList.drop (r.toNat + 1)).take (count.toNat - (r.toNat + 1)))).1,
              cloud', r', w') ∧
          cloud'.size = cloud.size ∧
          w'.toNat = w.toNat + ((compactL vv
            ((cloud.toList.drop (r.toNat + 1)).take (count.toNat - (r.toNat + 1)))).2.length + 1) ∧
          cloud'.toList.take w'.toNat = P ++ cloud.getD r.toNat 0 :: (compactL vv
            ((cloud.toList.drop (r.toNat + 1)).take (count.toNat - (r.toNat + 1)))).2 := by
        have hw1 := toNat_succ w (by omega)
        have hdrop : (cloud.setIfInBounds w.toNat (cloud.getD r.toNat 0)).toList.drop (r.toNat + 1) =
            cloud.toList.drop (r.toNat + 1) := by
          rw [Array.toList_setIfInBounds, drop_set_lt _ _ _ _ (by omega)]
        have htake : (cloud.setIfInBounds w.toNat (cloud.getD r.toNat 0)).toList.take (w.toNat + 1) =
            P ++ [cloud.getD r.toNat 0] := by
          rw [Array.toList_setIfInBounds, take_set_succ _ _ _ (by simp; omega), hP]
        obtain ⟨cloud', r', w', heq, h1, h2, h3⟩ :=
          ih vv (cloud.setIfInBounds w.toNat (cloud.getD r.toNat 0)) (r + 1) (w + 1)
            (P ++ [cloud.getD r.toNat 0]) hv (by rw [Array.size_setIfInBounds]; exact hcl)
            (by omega) (by omega) (by rw [Array.size_setIfInBounds]; exact hcs)
            (by rw [hw1]; exact htake) (by omega)
        rw [hr1, hdrop] at heq h2 h3
        rw [Array.size_setIfInBounds] at h1
        refine ⟨cloud', r', w', heq, h1, by rw [h2, hw1]; omega, ?_⟩
        rw [h3]; simp
      -- A step that absorbs it, leaving the vector `vv2`.
      have absorb : ∀ (vv2 : Array UInt64), vv2.size = vv.size →
          ∃ cloud' r' w', ctx_compact.loop1 vv2 cloud count (r + 1) w fuel =
            some ((compactL vv2 ((cloud.toList.drop (r.toNat + 1)).take (count.toNat - (r.toNat + 1)))).1,
              cloud', r', w') ∧
          cloud'.size = cloud.size ∧
          w'.toNat = w.toNat + (compactL vv2
            ((cloud.toList.drop (r.toNat + 1)).take (count.toNat - (r.toNat + 1)))).2.length ∧
          cloud'.toList.take w'.toNat = P ++ (compactL vv2
            ((cloud.toList.drop (r.toNat + 1)).take (count.toNat - (r.toNat + 1)))).2 := by
        intro vv2 hsz
        have := ih vv2 cloud (r + 1) w P (by rw [hsz]; exact hv) hcl (by omega) (by omega) hcs hP
          (by omega)
        rw [hr1] at this
        exact this
      by_cases h1 : (dotActor (cloud.getD r.toNat 0)).toNat < vv.size
      · have hb1 : decide (dotActor (cloud.getD r.toNat 0) < vv.size.toUInt32) = true :=
          decide_eq_true ((lt_size_iff vv hv _).mpr h1)
        by_cases h2 : dotSeq (cloud.getD r.toNat 0) ≤ vv.getD (dotActor (cloud.getD r.toNat 0)).toNat 0
        · have hb2 : decide (dotSeq (cloud.getD r.toNat 0) ≤
              vv.getD (dotActor (cloud.getD r.toNat 0)).toNat 0) = true := decide_eq_true h2
          simp only [hb1, hb2, ↓reduceIte, Option.bind_some, Bool.not_true, Bool.false_eq_true]
          rw [compactL, if_pos h1, if_pos h2]
          exact absorb vv rfl
        · have hb2 : decide (dotSeq (cloud.getD r.toNat 0) ≤
              vv.getD (dotActor (cloud.getD r.toNat 0)).toNat 0) = false := decide_eq_false h2
          by_cases h3 : dotSeq (cloud.getD r.toNat 0) -
              vv.getD (dotActor (cloud.getD r.toNat 0)).toNat 0 = 1
          · have hb3 : (dotSeq (cloud.getD r.toNat 0) -
                vv.getD (dotActor (cloud.getD r.toNat 0)).toNat 0 == 1) = true := beq_iff_eq.mpr h3
            simp only [hb1, hb2, hb3, ↓reduceIte, Option.bind_some, Bool.not_true, Bool.false_eq_true]
            rw [compactL, if_pos h1, if_neg h2, if_pos h3]
            exact absorb _ (Array.size_setIfInBounds ..)
          · have hb3 : (dotSeq (cloud.getD r.toNat 0) -
                vv.getD (dotActor (cloud.getD r.toNat 0)).toNat 0 == 1) = false := beq_false_of_ne h3
            simp only [hb1, hb2, hb3, ↓reduceIte, Option.bind_some, Bool.not_false,
              Bool.false_eq_true]
            rw [compactL, if_pos h1, if_neg h2, if_neg h3]
            simp only [List.length_cons]
            exact keep
      · have hb1 : decide (dotActor (cloud.getD r.toNat 0) < vv.size.toUInt32) = false :=
          decide_eq_false (fun h => h1 ((lt_size_iff vv hv _).mp h))
        simp only [hb1, ↓reduceIte, Option.bind_some, Bool.not_false, Bool.false_eq_true]
        rw [compactL, if_neg h1]
        simp only [List.length_cons]
        exact keep
    · have hc : decide (r < count) = false :=
        decide_eq_false (fun h => hlt (UInt32.lt_iff_toNat_lt.mp h))
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      have hR : (cloud.toList.drop r.toNat).take (count.toNat - r.toNat) = [] := by
        rw [show count.toNat - r.toNat = 0 by omega]; simp
      rw [hR]
      refine ⟨cloud, r, w, rfl, rfl, by simp [compactL], ?_⟩
      simp [compactL, hP]

/-! ## Dots: counting the entry join -/

theorem toNat_succ64 (k : UInt64) (h : k.toNat + 1 < 2 ^ 64) : (k + 1).toNat = k.toNat + 1 := by
  rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 by decide]
  exact Nat.mod_eq_of_lt h

/-- The first loop of `dots_join_count` counts what the first loop of
`dots_join_into` stores. -/
theorem dots_count_loop1 (a b : Array Dotted) (a_vv a_cloud b_vv b_cloud : Array UInt64)
    (ca cb : UInt64 → Bool) (F : Nat)
    (hca : ∀ f, F ≤ f → ∀ w, ctx_contains a_vv a_cloud w f = some (ca w))
    (hcb : ∀ f, F ≤ f → ∀ w, ctx_contains b_vv b_cloud w f = some (cb w))
    (ha : a.size < 2 ^ 32) (hb : b.size < 2 ^ 32)
    (fuel : Nat) : ∀ (i j : UInt32) (k : UInt64),
    i.toNat ≤ a.size → j.toNat ≤ b.size → k.toNat ≤ i.toNat + j.toNat →
    F + (a.size - i.toNat) + (b.size - j.toNat) < fuel →
    ∃ i' j' k', dots_join_count.loop1 a a_vv a_cloud b b_vv b_cloud i j k fuel = some (i', j', k') ∧
      i'.toNat ≤ a.size ∧ j'.toNat ≤ b.size ∧ k'.toNat ≤ i'.toNat + j'.toNat ∧
      k'.toNat + ((a.toList.drop i'.toNat).filter (fun x => !cb x.dot)).length +
          ((b.toList.drop j'.toNat).filter (fun y => !ca y.dot)).length =
        k.toNat + (dotsJoin ca cb (a.toList.drop i.toNat) (b.toList.drop j.toNat)).length := by
  induction fuel with
  | zero => intro i j k _ _ _ hf; omega
  | succ fuel ih =>
    intro i j k hi hj hk hf
    unfold dots_join_count.loop1
    by_cases hc : i.toNat < a.size ∧ j.toNat < b.size
    · obtain ⟨hia, hjb⟩ := hc
      have hc1 : decide (i < a.size.toUInt32) = true := decide_eq_true ((lt_size_iff a ha i).mpr hia)
      have hc2 : decide (j < b.size.toUInt32) = true := decide_eq_true ((lt_size_iff b hb j).mpr hjb)
      have hF : F ≤ fuel := by omega
      simp only [hc1, hc2, Bool.and_self, ↓reduceIte, dotted_less_eq, Option.bind_eq_bind,
        Option.bind_some, Option.pure_def, hca fuel hF, hcb fuel hF]
      have ea := drop_cons_getD a i.toNat default hia
      have eb := drop_cons_getD b j.toNat default hjb
      have hi1 := toNat_succ i (by omega)
      have hj1 := toNat_succ j (by omega)
      have hk1 := toNat_succ64 k (by omega)
      have key : ∀ (w : Dotted) (i2 j2 : UInt32), i2.toNat ≤ a.size → j2.toNat ≤ b.size →
          i.toNat + j.toNat < i2.toNat + j2.toNat →
          dotsJoin ca cb (a.toList.drop i.toNat) (b.toList.drop j.toNat) =
            w :: dotsJoin ca cb (a.toList.drop i2.toNat) (b.toList.drop j2.toNat) →
          F + (a.size - i2.toNat) + (b.size - j2.toNat) < fuel →
          ∃ i' j' k', dots_join_count.loop1 a a_vv a_cloud b b_vv b_cloud i2 j2 (k + 1) fuel =
              some (i', j', k') ∧
            i'.toNat ≤ a.size ∧ j'.toNat ≤ b.size ∧ k'.toNat ≤ i'.toNat + j'.toNat ∧
            k'.toNat + ((a.toList.drop i'.toNat).filter (fun x => !cb x.dot)).length +
                ((b.toList.drop j'.toNat).filter (fun y => !ca y.dot)).length =
              k.toNat + (dotsJoin ca cb (a.toList.drop i.toNat) (b.toList.drop j.toNat)).length := by
        intro w i2 j2 hi2 hj2 hii hu hm
        rw [hu]
        simp only [List.length_cons]
        obtain ⟨i', j', k', heq, h1, h2, h3, h4⟩ := ih i2 j2 (k + 1) hi2 hj2 (by rw [hk1]; omega) hm
        rw [hk1] at h4
        exact ⟨i', j', k', heq, h1, h2, h3, by omega⟩
      have key0 : ∀ (i2 j2 : UInt32), i2.toNat ≤ a.size → j2.toNat ≤ b.size →
          i.toNat + j.toNat < i2.toNat + j2.toNat →
          dotsJoin ca cb (a.toList.drop i.toNat) (b.toList.drop j.toNat) =
            dotsJoin ca cb (a.toList.drop i2.toNat) (b.toList.drop j2.toNat) →
          F + (a.size - i2.toNat) + (b.size - j2.toNat) < fuel →
          ∃ i' j' k', dots_join_count.loop1 a a_vv a_cloud b b_vv b_cloud i2 j2 k fuel =
              some (i', j', k') ∧
            i'.toNat ≤ a.size ∧ j'.toNat ≤ b.size ∧ k'.toNat ≤ i'.toNat + j'.toNat ∧
            k'.toNat + ((a.toList.drop i'.toNat).filter (fun x => !cb x.dot)).length +
                ((b.toList.drop j'.toNat).filter (fun y => !ca y.dot)).length =
              k.toNat + (dotsJoin ca cb (a.toList.drop i.toNat) (b.toList.drop j.toNat)).length := by
        intro i2 j2 hi2 hj2 hii hu hm
        rw [hu]
        exact ih i2 j2 k hi2 hj2 (by omega) hm
      have hcc := dotsJoin.eq_3 ca cb (a.getD i.toNat default) (a.toList.drop (i.toNat + 1))
        (b.getD j.toNat default) (b.toList.drop (j.toNat + 1))
      rw [← ea, ← eb] at hcc
      by_cases hxy : dottedLess (a.getD i.toNat default) (b.getD j.toNat default) = true
      · by_cases hcov : cb (a.getD i.toNat default).dot = true
        · simp only [hxy, hcov, ↓reduceIte, Bool.not_true, Bool.false_eq_true, Option.bind_some]
          refine key0 (i + 1) j (by omega) hj (by omega) ?_ (by omega)
          rw [hcc, if_pos hxy, if_pos hcov, hi1]
        · have hcov' : cb (a.getD i.toNat default).dot = false := by simpa using hcov
          simp only [hxy, hcov', ↓reduceIte, Bool.not_false, Option.bind_some]
          refine key (a.getD i.toNat default) (i + 1) j (by omega) hj (by omega) ?_ (by omega)
          rw [hcc, if_pos hxy, if_neg hcov, hi1]
      · have hxy' : dottedLess (a.getD i.toNat default) (b.getD j.toNat default) = false := by
          simpa using hxy
        by_cases hyx : dottedLess (b.getD j.toNat default) (a.getD i.toNat default) = true
        · by_cases hcov : ca (b.getD j.toNat default).dot = true
          · simp only [hxy', hyx, hcov, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
              Option.bind_some]
            refine key0 i (j + 1) hi (by omega) (by omega) ?_ (by omega)
            rw [hcc, if_neg hxy, if_pos hyx, if_pos hcov, hj1]
          · have hcov' : ca (b.getD j.toNat default).dot = false := by simpa using hcov
            simp only [hxy', hyx, hcov', ↓reduceIte, Bool.not_false, Bool.false_eq_true,
              Option.bind_some]
            refine key (b.getD j.toNat default) i (j + 1) hi (by omega) (by omega) ?_ (by omega)
            rw [hcc, if_neg hxy, if_pos hyx, if_neg hcov, hj1]
        · have hyx' : dottedLess (b.getD j.toNat default) (a.getD i.toNat default) = false := by
            simpa using hyx
          simp only [hxy', hyx', ↓reduceIte, Bool.false_eq_true, Option.bind_some]
          refine key (a.getD i.toNat default) (i + 1) (j + 1) (by omega) (by omega) (by omega) ?_
            (by omega)
          rw [hcc, if_neg hxy, if_neg hyx, hi1, hj1]
    · have hc' : (decide (i < a.size.toUInt32) && decide (j < b.size.toUInt32)) = false := by
        rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not,
          lt_size_iff a ha, lt_size_iff b hb]
        omega
      simp only [hc', Bool.false_eq_true, ↓reduceIte]
      refine ⟨i, j, k, rfl, hi, hj, hk, ?_⟩
      by_cases hia : i.toNat = a.size
      · rw [drop_size a i.toNat (by omega)]
        simp [dotsJoin]
      · rw [drop_size b j.toNat (by omega), dotsJoin_nil_right]
        simp

theorem dots_count_loop2 (a : Array Dotted) (b_vv b_cloud : Array UInt64) (cb : UInt64 → Bool)
    (F : Nat) (hcb : ∀ f, F ≤ f → ∀ w, ctx_contains b_vv b_cloud w f = some (cb w))
    (ha : a.size < 2 ^ 32) (fuel : Nat) : ∀ (i : UInt32) (k : UInt64),
    i.toNat ≤ a.size → k.toNat + (a.size - i.toNat) < 2 ^ 64 → F + (a.size - i.toNat) < fuel →
    ∃ i' k', dots_join_count.loop2 a b_vv b_cloud i k fuel = some (i', k') ∧
      k'.toNat = k.toNat + ((a.toList.drop i.toNat).filter (fun x => !cb x.dot)).length := by
  induction fuel with
  | zero => intro i k _ _ hf; omega
  | succ fuel ih =>
    intro i k hi hk hf
    unfold dots_join_count.loop2
    by_cases hia : i.toNat < a.size
    · have hc1 : decide (i < a.size.toUInt32) = true := decide_eq_true ((lt_size_iff a ha i).mpr hia)
      have hF : F ≤ fuel := by omega
      simp only [hc1, ↓reduceIte, Option.bind_eq_bind, hcb fuel hF, Option.bind_some, Option.pure_def]
      have hi1 := toNat_succ i (by omega)
      have ea := drop_cons_getD a i.toNat default hia
      rw [ea, List.filter_cons]
      by_cases hcov : cb (a.getD i.toNat default).dot = true
      · simp only [hcov, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.bind_some]
        have := ih (i + 1) k (by omega) (by omega) (by omega)
        rw [hi1] at this
        exact this
      · have hcov' : cb (a.getD i.toNat default).dot = false := by simpa using hcov
        simp only [hcov', Bool.not_false, ↓reduceIte, Option.bind_some, List.length_cons]
        have hk1 := toNat_succ64 k (by omega)
        obtain ⟨i', k', heq, hk'⟩ := ih (i + 1) (k + 1) (by omega) (by omega) (by omega)
        rw [hi1, hk1] at hk'
        exact ⟨i', k', heq, by omega⟩
    · have hc1 : decide (i < a.size.toUInt32) = false :=
        decide_eq_false (fun h => hia ((lt_size_iff a ha i).mp h))
      simp only [hc1, Bool.false_eq_true, ↓reduceIte]
      exact ⟨i, k, rfl, by rw [drop_size a i.toNat (by omega)]; simp⟩

theorem dots_count_loop3_eq (fuel : Nat) : ∀ (b : Array Dotted) (a_vv a_cloud : Array UInt64)
    (j : UInt32) (k : UInt64), dots_join_count.loop3 a_vv a_cloud b j k fuel =
      dots_join_count.loop2 b a_vv a_cloud j k fuel := by
  induction fuel with
  | zero => intro b a_vv a_cloud j k; rfl
  | succ fuel ih =>
    intro b a_vv a_cloud j k
    unfold dots_join_count.loop3 dots_join_count.loop2
    simp only [ih]

/-- **`dots_join_count` returns the length of the entry join.** -/
theorem dots_join_count_spec (a b : Array Dotted) (a_vv a_cloud b_vv b_cloud : Array UInt64)
    (ca cb : UInt64 → Bool) (F : Nat)
    (hca : ∀ f, F ≤ f → ∀ w, ctx_contains a_vv a_cloud w f = some (ca w))
    (hcb : ∀ f, F ≤ f → ∀ w, ctx_contains b_vv b_cloud w f = some (cb w))
    (ha : a.size < 2 ^ 32) (hb : b.size < 2 ^ 32) (fuel : Nat) (hf : F + a.size + b.size < fuel) :
    ∃ c, dots_join_count a a_vv a_cloud b b_vv b_cloud fuel = some c ∧
      c.toNat = (dotsJoin ca cb a.toList b.toList).length := by
  obtain ⟨i1, j1, k1, e1, hi1, hj1, hk1, hsum⟩ :=
    dots_count_loop1 a b a_vv a_cloud b_vv b_cloud ca cb F hca hcb ha hb fuel 0 0 0 (by simp)
      (by simp) (by simp) (by simp; omega)
  simp only [UInt32.toNat_zero, List.drop_zero, UInt64.toNat_zero, Nat.zero_add] at hsum
  obtain ⟨i2, k2, e2, hk2⟩ := dots_count_loop2 a b_vv b_cloud cb F hcb ha fuel i1 k1 hi1 (by omega)
    (by omega)
  have hfa := List.length_filter_le (fun x : Dotted => !cb x.dot) (a.toList.drop i1.toNat)
  simp only [List.length_drop, Array.length_toList] at hfa
  obtain ⟨j3, k3, e3, hk3⟩ := dots_count_loop2 b a_vv a_cloud ca F hca hb fuel j1 k2 hj1 (by omega)
    (by omega)
  refine ⟨k3, ?_, by omega⟩
  unfold dots_join_count
  simp only [Option.bind_eq_bind, e1, Option.bind_some, e2, dots_count_loop3_eq, e3]
  rfl

/-! ## Dots: the merge -/

/-- **`ctx_compact` computes `compactL`** on the first `count` cloud words:
the vector it leaves and the dots it keeps, stored at the front of the
cloud. -/
theorem ctx_compact_spec (vv cloud : Array UInt64) (count : UInt32) (hv : vv.size < 2 ^ 32)
    (hc : cloud.size < 2 ^ 32) (hcount : count.toNat ≤ cloud.size) (fuel : Nat)
    (hf : count.toNat < fuel) :
    ∃ cloud', ctx_compact vv cloud count fuel =
        some ((compactL vv (cloud.toList.take count.toNat)).2.length.toUInt32,
          (compactL vv (cloud.toList.take count.toNat)).1, cloud') ∧
      cloud'.size = cloud.size ∧
      cloud'.toList.take (compactL vv (cloud.toList.take count.toNat)).2.length =
        (compactL vv (cloud.toList.take count.toNat)).2 := by
  obtain ⟨cloud', r', w', heq, hsize, hw, htake⟩ :=
    ctx_compact_loop count fuel vv cloud 0 0 [] hv hc (by simp) (by simp) hcount (by simp)
      (by simpa using hf)
  simp only [UInt32.toNat_zero, List.drop_zero, Nat.sub_zero, Nat.zero_add, List.nil_append] at heq hw htake
  have hw' : w' = (compactL vv (cloud.toList.take count.toNat)).2.length.toUInt32 := by
    apply UInt32.toNat.inj
    rw [hw]
    show _ = (UInt32.ofNat _).toNat
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by have := w'.toNat_lt; omega)]
  refine ⟨cloud', ?_, hsize, by rw [← hw]; exact htake⟩
  unfold ctx_compact
  simp only [Option.bind_eq_bind, heq, Option.bind_some, hw']
  rfl

/-- A dot store in the package's layout: the sorted entries, the vector and
the sorted cloud (the live prefixes of the three spans). -/
structure DotsState where
  entries : List Dotted
  vv : Array UInt64
  cloud : List UInt64

/-- The context lookup of a state, as a Boolean. -/
def DotsState.covers (s : DotsState) (w : UInt64) : Bool := decide (ctxHas s.vv s.cloud w)

/-- The join of two states as `dots_merge` computes it: the entry join
under the two context lookups, the pointwise maximum of the vectors, and
the union of the clouds compacted against it. -/
def dotsJoinState (a b : DotsState) : DotsState where
  entries := dotsJoin a.covers b.covers a.entries b.entries
  vv := (compactL (vvJoin a.vv b.vv) (gsetUnion a.cloud b.cloud)).1
  cloud := (compactL (vvJoin a.vv b.vv) (gsetUnion a.cloud b.cloud)).2

theorem toNat_len32 (n : Nat) (h : n < 2 ^ 32) : (n.toUInt32).toNat = n := by
  show (UInt32.ofNat _).toNat = _
  rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt h

/-- **`dots_merge` computes `dotsJoinState`.** For sources and destinations
whose lengths fit the 32-bit span length, three vectors of one length,
strictly increasing source clouds and fuel above the source lengths, the
merge returns `Ok` with the sizes of the joined state, its entries at the
front of the destination, its vector, and its cloud at the front of the
destination cloud, exactly when the entry join fits the destination and the
union of the two clouds fits the destination cloud; otherwise `Err(.Full)`
with the three destinations untouched. -/
theorem dots_merge_spec (dst a b : Array Dotted)
    (dst_vv dst_cloud a_vv a_cloud b_vv b_cloud : Array UInt64)
    (hd : dst.size < 2 ^ 32) (ha : a.size < 2 ^ 32) (hb : b.size < 2 ^ 32)
    (hdc : dst_cloud.size < 2 ^ 32) (hac : a_cloud.size < 2 ^ 32) (hbc : b_cloud.size < 2 ^ 32)
    (hdv : dst_vv.size < 2 ^ 32) (hav : a_vv.size = dst_vv.size) (hbv : b_vv.size = dst_vv.size)
    (sa : a_cloud.toList.Pairwise (· < ·)) (sb : b_cloud.toList.Pairwise (· < ·))
    (fuel : Nat)
    (hf : a.size + b.size + a_cloud.size + b_cloud.size + dst_vv.size + 1 < fuel) :
    let A : DotsState := ⟨a.toList, a_vv, a_cloud.toList⟩
    let B : DotsState := ⟨b.toList, b_vv, b_cloud.toList⟩
    let J := dotsJoinState A B
    if J.entries.length ≤ dst.size ∧ (gsetUnion a_cloud.toList b_cloud.toList).length ≤ dst_cloud.size
    then
      ∃ out_cloud, dots_merge dst dst_vv dst_cloud a a_vv a_cloud b b_vv b_cloud fuel =
          some (.Ok { count := J.entries.length.toUInt32, cloud := J.cloud.length.toUInt32 },
            splice dst 0 J.entries, J.vv, out_cloud) ∧
        out_cloud.size = dst_cloud.size ∧ out_cloud.toList.take J.cloud.length = J.cloud
    else
      dots_merge dst dst_vv dst_cloud a a_vv a_cloud b b_vv b_cloud fuel =
        some (.Err .Full, dst, dst_vv, dst_cloud) := by
  intro A B J
  have hca : ∀ f, a_cloud.size + b_cloud.size + 1 ≤ f → ∀ w,
      ctx_contains a_vv a_cloud w f = some (A.covers w) := fun f hf w =>
    ctx_contains_spec a_vv a_cloud (by omega) hac sa w f (by omega)
  have hcb : ∀ f, a_cloud.size + b_cloud.size + 1 ≤ f → ∀ w,
      ctx_contains b_vv b_cloud w f = some (B.covers w) := fun f hf w =>
    ctx_contains_spec b_vv b_cloud (by omega) hbc sb w f (by omega)
  have hEle := dotsJoin_length_le A.covers B.covers a.toList b.toList
  have hUle := gsetUnion_length_le a_cloud.toList b_cloud.toList
  simp only [Array.length_toList] at hEle hUle
  have hJe : J.entries = dotsJoin A.covers B.covers a.toList b.toList := rfl
  -- The two capacity tests.
  have hE : (if decide (a.size.toUInt32.toUInt64 + b.size.toUInt32.toUInt64 ≤
        dst.size.toUInt32.toUInt64) = true then some true
      else (dots_join_count a a_vv a_cloud b b_vv b_cloud fuel).bind fun r3 =>
        some (decide (r3 ≤ dst.size.toUInt32.toUInt64))) =
      some (decide (J.entries.length ≤ dst.size)) := by
    by_cases hsum : a.size + b.size ≤ dst.size
    · rw [if_pos (decide_eq_true ((sum_fits a b dst ha hb hd).mpr hsum))]
      rw [decide_eq_true (by rw [hJe]; omega)]
    · rw [if_neg (by
        rw [decide_eq_true_eq]; exact fun h => hsum ((sum_fits a b dst ha hb hd).mp h))]
      obtain ⟨c, hcount, hcn⟩ := dots_join_count_spec a b a_vv a_cloud b_vv b_cloud A.covers B.covers
        (a_cloud.size + b_cloud.size + 1) hca hcb ha hb fuel (by omega)
      rw [hcount, Option.bind_some, hJe, ← hcn]
      exact congrArg some (decide_eq_decide.mpr (le_size64 dst hd c))
  have hC : (if decide (a_cloud.size.toUInt32.toUInt64 + b_cloud.size.toUInt32.toUInt64 ≤
        dst_cloud.size.toUInt32.toUInt64) = true then some true
      else (gset_union_count a_cloud b_cloud fuel).bind fun r5 =>
        some (decide (r5 ≤ dst_cloud.size.toUInt32.toUInt64))) =
      some (decide ((gsetUnion a_cloud.toList b_cloud.toList).length ≤ dst_cloud.size)) := by
    by_cases hsum : a_cloud.size + b_cloud.size ≤ dst_cloud.size
    · rw [if_pos (decide_eq_true ((sum_fits a_cloud b_cloud dst_cloud hac hbc hdc).mpr hsum))]
      rw [decide_eq_true (by omega)]
    · rw [if_neg (by
        rw [decide_eq_true_eq]
        exact fun h => hsum ((sum_fits a_cloud b_cloud dst_cloud hac hbc hdc).mp h))]
      obtain ⟨c, hcount, hcn⟩ := gset_union_count_spec a_cloud b_cloud hac hbc fuel (by omega)
      rw [hcount, Option.bind_some, ← hcn]
      exact congrArg some (decide_eq_decide.mpr (le_size64 dst_cloud hdc c))
  unfold dots_merge
  simp only [hav, hbv, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    Option.bind_eq_bind, Option.pure_def, hE, hC, Option.bind_some]
  by_cases hfit : J.entries.length ≤ dst.size ∧
      (gsetUnion a_cloud.toList b_cloud.toList).length ≤ dst_cloud.size
  · rw [if_pos hfit]
    have hinto := dots_join_into_spec dst a b a_vv a_cloud b_vv b_cloud A.covers B.covers
      (a_cloud.size + b_cloud.size + 1) hca hcb hd ha hb hfit.1 fuel (by omega)
    have hvv := frontier_join_into_spec dst_vv a_vv b_vv hdv hav hbv fuel (by omega)
    have hun := gset_union_into_spec dst_cloud a_cloud b_cloud hdc hac hbc hfit.2 fuel (by omega)
    have hlen := toNat_len32 (gsetUnion a_cloud.toList b_cloud.toList).length (by omega)
    obtain ⟨out_cloud, hcomp, hsize, htake⟩ := ctx_compact_spec (vvJoin a_vv b_vv)
      (splice dst_cloud 0 (gsetUnion a_cloud.toList b_cloud.toList))
      (gsetUnion a_cloud.toList b_cloud.toList).length.toUInt32
      (by rw [vvJoin_size]; omega)
      (by rw [splice_size _ _ _ (by omega)]; exact hdc)
      (by rw [hlen, splice_size _ _ _ (by omega)]; exact hfit.2) fuel (by rw [hlen]; omega)
    rw [hlen, splice_take] at hcomp htake
    rw [splice_size _ _ _ (by omega)] at hsize
    refine ⟨out_cloud, ?_, hsize, htake⟩
    simp only [decide_eq_true hfit.1, decide_eq_true hfit.2, Bool.and_self, ↓reduceIte, hinto,
      Option.bind_some, hvv, hun, hcomp]
    rfl
  · rw [if_neg hfit]
    have hb' : (decide (J.entries.length ≤ dst.size) &&
        decide ((gsetUnion a_cloud.toList b_cloud.toList).length ≤ dst_cloud.size)) = false := by
      rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
      by_cases h : J.entries.length ≤ dst.size
      · exact Or.inr (fun h' => hfit ⟨h, h'⟩)
      · exact Or.inl h
    simp only [hb', Bool.false_eq_true, ↓reduceIte, Option.bind_some]

/-! ## Dots: the entry join against the model -/

theorem dottedLess_iff (x y : Dotted) : dottedLess x y = true ↔
    x.key.toNat < y.key.toNat ∨ (x.key.toNat = y.key.toNat ∧ x.dot.toNat < y.dot.toNat) := by
  simp only [dottedLess, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    UInt64.lt_iff_toNat_lt]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨by rw [h1], h2⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨UInt64.toNat.inj h1, h2⟩

theorem dottedLess_irrefl (x : Dotted) : ¬ dottedLess x x = true := by
  rw [dottedLess_iff]; omega

theorem dottedLess_trans (x y z : Dotted) (h₁ : dottedLess x y = true) (h₂ : dottedLess y z = true) :
    dottedLess x z = true := by
  rw [dottedLess_iff] at *; omega

theorem dottedLess_total (x y : Dotted) (h₁ : ¬ dottedLess x y = true) (h₂ : ¬ dottedLess y x = true) :
    x = y := by
  rw [dottedLess_iff] at h₁ h₂
  have hk : x.key = y.key := UInt64.toNat.inj (by omega)
  have hd : x.dot = y.dot := UInt64.toNat.inj (by omega)
  cases x; cases y; simp only [Dotted.mk.injEq]; exact ⟨hk, hd⟩

/-- The entry layout: strictly increasing by key, then dot. -/
def EntriesSorted (l : List Dotted) : Prop := l.Pairwise (fun x y => dottedLess x y = true)

/-- An entry below the head of a sorted list is not in it. -/
theorem not_mem_of_less (x y : Dotted) (l : List Dotted) (hs : EntriesSorted (y :: l))
    (h : dottedLess x y = true) : ¬ x ∈ y :: l := by
  intro hx
  have hy := List.pairwise_cons.mp hs
  rcases List.mem_cons.mp hx with he | he
  · rw [he] at h; exact dottedLess_irrefl y h
  · exact dottedLess_irrefl x (dottedLess_trans x y x h (hy.1 x he))

theorem dotsJoin_subset (ca cb : UInt64 → Bool) (la lb : List Dotted) (e : Dotted)
    (he : e ∈ dotsJoin ca cb la lb) : e ∈ la ∨ e ∈ lb := by
  fun_induction dotsJoin ca cb la lb with
  | case1 lb => exact Or.inr (List.mem_filter.mp he).1
  | case2 x la => exact Or.inl (List.mem_filter.mp he).1
  | case3 x la y lb hxy hcov ih =>
    rcases ih he with h | h
    · exact Or.inl (List.mem_cons_of_mem x h)
    · exact Or.inr h
  | case4 x la y lb hxy hcov ih =>
    rcases List.mem_cons.mp he with h | h
    · exact Or.inl (h ▸ List.mem_cons_self)
    · rcases ih h with h | h
      · exact Or.inl (List.mem_cons_of_mem x h)
      · exact Or.inr h
  | case5 x la y lb hxy hyx hcov ih =>
    rcases ih he with h | h
    · exact Or.inl h
    · exact Or.inr (List.mem_cons_of_mem y h)
  | case6 x la y lb hxy hyx hcov ih =>
    rcases List.mem_cons.mp he with h | h
    · exact Or.inr (h ▸ List.mem_cons_self)
    · rcases ih h with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem y h)
  | case7 x la y lb hxy hyx ih =>
    rcases List.mem_cons.mp he with h | h
    · exact Or.inl (h ▸ List.mem_cons_self)
    · rcases ih h with h | h
      · exact Or.inl (List.mem_cons_of_mem x h)
      · exact Or.inr (List.mem_cons_of_mem y h)

/-- **The entries of the join**, for sorted lists: an entry both sides
hold, or an entry one side holds whose dot the other context does not
contain. -/
theorem dotsJoin_mem (ca cb : UInt64 → Bool) (la lb : List Dotted) (sa : EntriesSorted la)
    (sb : EntriesSorted lb) (e : Dotted) :
    e ∈ dotsJoin ca cb la lb ↔
      (e ∈ la ∧ e ∈ lb) ∨ (e ∈ la ∧ cb e.dot = false) ∨ (e ∈ lb ∧ ca e.dot = false) := by
  fun_induction dotsJoin ca cb la lb with
  | case1 lb => simp [List.mem_filter]
  | case2 x la => simp [List.mem_filter]
  | case3 x la y lb hxy hcov ih =>
    have hn := not_mem_of_less x y lb sb hxy
    rw [ih (List.pairwise_cons.mp sa).2 sb]
    simp only [List.mem_cons] at hn ⊢
    grind
  | case4 x la y lb hxy hcov ih =>
    have hn := not_mem_of_less x y lb sb hxy
    rw [List.mem_cons, ih (List.pairwise_cons.mp sa).2 sb]
    simp only [List.mem_cons] at hn ⊢
    grind
  | case5 x la y lb hxy hyx hcov ih =>
    have hn := not_mem_of_less y x la sa hyx
    rw [ih sa (List.pairwise_cons.mp sb).2]
    simp only [List.mem_cons] at hn ⊢
    grind
  | case6 x la y lb hxy hyx hcov ih =>
    have hn := not_mem_of_less y x la sa hyx
    rw [List.mem_cons, ih sa (List.pairwise_cons.mp sb).2]
    simp only [List.mem_cons] at hn ⊢
    grind
  | case7 x la y lb hxy hyx ih =>
    have hxe : x = y := dottedLess_total x y hxy hyx
    subst hxe
    have hna : ¬ x ∈ la := fun h => dottedLess_irrefl x ((List.pairwise_cons.mp sa).1 x h)
    have hnb : ¬ x ∈ lb := fun h => dottedLess_irrefl x ((List.pairwise_cons.mp sb).1 x h)
    rw [List.mem_cons, ih (List.pairwise_cons.mp sa).2 (List.pairwise_cons.mp sb).2]
    simp only [List.mem_cons]
    grind

theorem dotsJoin_sorted (ca cb : UInt64 → Bool) (la lb : List Dotted) (sa : EntriesSorted la)
    (sb : EntriesSorted lb) : EntriesSorted (dotsJoin ca cb la lb) := by
  unfold EntriesSorted at *
  fun_induction dotsJoin ca cb la lb with
  | case1 lb => exact List.Pairwise.sublist List.filter_sublist sb
  | case2 x la => exact List.Pairwise.sublist List.filter_sublist sa
  | case3 x la y lb hxy hcov ih => exact ih (List.pairwise_cons.mp sa).2 sb
  | case4 x la y lb hxy hcov ih =>
    have ha' := List.pairwise_cons.mp sa
    have hb' := List.pairwise_cons.mp sb
    refine List.pairwise_cons.mpr ⟨?_, ih ha'.2 sb⟩
    intro z hz
    rcases dotsJoin_subset _ _ _ _ z hz with h | h
    · exact ha'.1 z h
    · rcases List.mem_cons.mp h with h | h
      · rw [h]; exact hxy
      · exact dottedLess_trans x y z hxy (hb'.1 z h)
  | case5 x la y lb hxy hyx hcov ih => exact ih sa (List.pairwise_cons.mp sb).2
  | case6 x la y lb hxy hyx hcov ih =>
    have ha' := List.pairwise_cons.mp sa
    have hb' := List.pairwise_cons.mp sb
    refine List.pairwise_cons.mpr ⟨?_, ih sa hb'.2⟩
    intro z hz
    rcases dotsJoin_subset _ _ _ _ z hz with h | h
    · rcases List.mem_cons.mp h with h | h
      · rw [h]; exact hyx
      · exact dottedLess_trans y x z hyx (ha'.1 z h)
    · exact hb'.1 z h
  | case7 x la y lb hxy hyx ih =>
    have hxe : x = y := dottedLess_total x y hxy hyx
    have ha' := List.pairwise_cons.mp sa
    have hb' := List.pairwise_cons.mp sb
    refine List.pairwise_cons.mpr ⟨?_, ih ha'.2 hb'.2⟩
    intro z hz
    rcases dotsJoin_subset _ _ _ _ z hz with h | h
    · exact ha'.1 z h
    · rw [hxe]; exact hb'.1 z h

/-! ## Dots: the context against the model -/

theorem seq_le_maxJoin (s x y : UInt64) : s ≤ maxJoin x y ↔ s ≤ x ∨ s ≤ y := by
  simp only [UInt64.le_iff_toNat_le, maxJoin_toNat]; omega

/-- The joined vector with the united cloud holds the dots of both
contexts. -/
theorem join_ctxHas (av bv : Array UInt64) (ac bc : List UInt64) (hv : av.size = bv.size)
    (w : UInt64) :
    ctxHas (vvJoin av bv) (gsetUnion ac bc) w ↔ ctxHas av ac w ∨ ctxHas bv bc w := by
  unfold ctxHas
  rw [vvJoin_size, gsetUnion_mem]
  by_cases h : (dotActor w).toNat < av.size
  · rw [vvJoin_getD av bv _ h, seq_le_maxJoin]
    have h' : (dotActor w).toNat < bv.size := by omega
    simp only [h, h', true_and]
    grind
  · have h' : ¬ (dotActor w).toNat < bv.size := by omega
    simp only [h, h', false_and, false_or]

theorem compactL_size : ∀ (l : List UInt64) (vv : Array UInt64), (compactL vv l).1.size = vv.size := by
  intro l
  induction l with
  | nil => intro vv; rfl
  | cons d l ih =>
    intro vv
    rw [compactL]
    split
    · split
      · exact ih vv
      · split
        · rw [ih, Array.size_setIfInBounds]
        · exact ih vv
    · exact ih vv

theorem compactL_sublist : ∀ (l : List UInt64) (vv : Array UInt64), (compactL vv l).2.Sublist l := by
  intro l
  induction l with
  | nil => intro vv; exact List.Sublist.refl _
  | cons d l ih =>
    intro vv
    rw [compactL]
    split
    · split
      · exact List.Sublist.cons d (ih vv)
      · split
        · exact List.Sublist.cons d (ih _)
        · exact List.Sublist.cons_cons d (ih vv)
    · exact List.Sublist.cons_cons d (ih vv)

/-- What the "directly extends" test of the compaction says in naturals. -/
theorem extends_iff (s v : UInt64) (h : ¬ s ≤ v) : s - v = 1 ↔ s.toNat = v.toNat + 1 := by
  have hle : v ≤ s := UInt64.le_of_lt (UInt64.not_le.mp h)
  have hsub := UInt64.toNat_sub_of_le s v hle
  rw [UInt64.le_iff_toNat_le] at h hle
  constructor
  · intro h1
    rw [h1] at hsub
    have : (1 : UInt64).toNat = 1 := rfl
    omega
  · intro h1
    apply UInt64.toNat.inj
    rw [hsub]
    have : (1 : UInt64).toNat = 1 := rfl
    omega

/-- **Compaction keeps the dots of the context.** -/
theorem compactL_ctxHas : ∀ (l : List UInt64) (vv : Array UInt64) (w : UInt64),
    ctxHas (compactL vv l).1 (compactL vv l).2 w ↔ ctxHas vv l w := by
  intro l
  induction l with
  | nil => intro vv w; rfl
  | cons d l ih =>
    intro vv w
    rw [compactL]
    by_cases h1 : (dotActor d).toNat < vv.size
    · rw [if_pos h1]
      by_cases h2 : dotSeq d ≤ vv.getD (dotActor d).toNat 0
      · rw [if_pos h2, ih]
        unfold ctxHas
        simp only [List.mem_cons]
        constructor
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        · rintro (h | h | h)
          · exact Or.inl h
          · rw [h]; exact Or.inl ⟨h1, h2⟩
          · exact Or.inr h
      · rw [if_neg h2]
        by_cases h3 : dotSeq d - vv.getD (dotActor d).toNat 0 = 1
        · rw [if_pos h3, ih]
          have hnat := (extends_iff _ _ h2).mp h3
          unfold ctxHas
          rw [Array.size_setIfInBounds, getD_setIfInBounds]
          simp only [List.mem_cons]
          by_cases ha : (dotActor d).toNat = (dotActor w).toNat
          · rw [if_pos ⟨ha, h1⟩]
            have ha' : dotActor w = dotActor d := UInt32.toNat.inj ha.symm
            rw [← ha]
            simp only [UInt64.le_iff_toNat_le]
            constructor
            · rintro (⟨_, h⟩ | h)
              · by_cases he : (dotSeq w).toNat = (dotSeq d).toNat
                · exact Or.inr (Or.inl (dot_inj w d ha' (UInt64.toNat.inj he)))
                · exact Or.inl ⟨h1, by omega⟩
              · exact Or.inr (Or.inr h)
            · rintro (⟨_, h⟩ | h | h)
              · exact Or.inl ⟨h1, by omega⟩
              · rw [h]; exact Or.inl ⟨h1, Nat.le_refl _⟩
              · exact Or.inr h
          · rw [if_neg (fun h => ha h.1)]
            have hne : w ≠ d := fun h => ha (by rw [h])
            simp only [hne, false_or]
        · rw [if_neg h3]
          have := ih vv w
          unfold ctxHas at this ⊢
          simp only [List.mem_cons]
          grind
    · rw [if_neg h1]
      have := ih vv w
      unfold ctxHas at this ⊢
      simp only [List.mem_cons]
      grind

/-! ## Dots: valid states -/

/-- A valid dot-store layout, the part of `dots_valid` the lattice laws
need: entries strictly increasing by key then dot, the cloud strictly
increasing, at most `DOT_ACTOR_LIMIT` actors with sequence numbers within
`DOT_SEQ_MAX`, and a compact context — every cloud dot belongs to an actor
of the vector and lies beyond the dot that would extend it. (`dots_valid`
also checks that every entry's dot is in the context; nothing here needs
it.) -/
structure DotsValid (s : DotsState) : Prop where
  entries_sorted : EntriesSorted s.entries
  cloud_sorted : s.cloud.Pairwise (· < ·)
  actors : s.vv.size ≤ 65536
  seqs : ∀ k, k < s.vv.size → s.vv.getD k 0 ≤ DOT_SEQ_MAX
  compact : ∀ d, d ∈ s.cloud → (dotActor d).toNat < s.vv.size ∧
    (s.vv.getD (dotActor d).toNat 0).toNat + 1 < (dotSeq d).toNat

theorem compactL_seqs : ∀ (l : List UInt64) (vv : Array UInt64),
    (∀ k, k < vv.size → vv.getD k 0 ≤ DOT_SEQ_MAX) →
    ∀ k, k < vv.size → (compactL vv l).1.getD k 0 ≤ DOT_SEQ_MAX := by
  intro l
  induction l with
  | nil => intro vv h; exact h
  | cons d l ih =>
    intro vv h
    rw [compactL]
    split
    · split
      · exact ih vv h
      · split
        · have := ih (vv.setIfInBounds (dotActor d).toNat (dotSeq d)) (by
            intro k hk
            rw [getD_setIfInBounds]
            split
            · exact dotSeq_le d
            · exact h k (by simpa using hk))
          simpa using this
        · exact ih vv h
    · exact ih vv h

/-- A vector entry no remaining cloud dot can reach stays as it is. -/
theorem compactL_frozen (a : Nat) : ∀ (l : List UInt64) (vv : Array UInt64),
    (∀ d, d ∈ l → (dotActor d).toNat = a → (vv.getD a 0).toNat + 1 < (dotSeq d).toNat) →
    (compactL vv l).1.getD a 0 = vv.getD a 0 := by
  intro l
  induction l with
  | nil => intro vv _; rfl
  | cons d l ih =>
    intro vv h
    have htail : ∀ d', d' ∈ l → (dotActor d').toNat = a →
        (vv.getD a 0).toNat + 1 < (dotSeq d').toNat :=
      fun d' hd' => h d' (List.mem_cons_of_mem d hd')
    rw [compactL]
    by_cases h1 : (dotActor d).toNat < vv.size
    · rw [if_pos h1]
      by_cases ha : (dotActor d).toNat = a
      · have hgap := h d List.mem_cons_self ha
        rw [← ha] at hgap
        have h2 : ¬ dotSeq d ≤ vv.getD (dotActor d).toNat 0 := by
          rw [UInt64.le_iff_toNat_le]; omega
        have h3 : ¬ dotSeq d - vv.getD (dotActor d).toNat 0 = 1 := by
          rw [extends_iff _ _ h2]; omega
        rw [if_neg h2, if_neg h3]
        exact ih vv htail
      · by_cases h2 : dotSeq d ≤ vv.getD (dotActor d).toNat 0
        · rw [if_pos h2]; exact ih vv htail
        · rw [if_neg h2]
          by_cases h3 : dotSeq d - vv.getD (dotActor d).toNat 0 = 1
          · rw [if_pos h3]
            have hsame : (vv.setIfInBounds (dotActor d).toNat (dotSeq d)).getD a 0 = vv.getD a 0 := by
              rw [getD_setIfInBounds, if_neg (fun hh => ha hh.1)]
            rw [ih _ (by rw [hsame]; exact htail), hsame]
          · rw [if_neg h3]; exact ih vv htail
    · rw [if_neg h1]; exact ih vv htail

/-- **Compaction of a sorted cloud leaves a compact context.** -/
theorem compactL_compact : ∀ (l : List UInt64) (vv : Array UInt64), l.Pairwise (· < ·) →
    (∀ d, d ∈ l → (dotActor d).toNat < vv.size) →
    ∀ d, d ∈ (compactL vv l).2 → (dotActor d).toNat < vv.size ∧
      ((compactL vv l).1.getD (dotActor d).toNat 0).toNat + 1 < (dotSeq d).toNat := by
  intro l
  induction l with
  | nil => intro vv _ _ d hd; simp [compactL] at hd
  | cons d₀ l ih =>
    intro vv hs hact d hd
    have hs' := List.pairwise_cons.mp hs
    have hact' : ∀ d, d ∈ l → (dotActor d).toNat < vv.size :=
      fun d' hd' => hact d' (List.mem_cons_of_mem d₀ hd')
    have h1 : (dotActor d₀).toNat < vv.size := hact d₀ List.mem_cons_self
    rw [compactL, if_pos h1] at hd ⊢
    by_cases h2 : dotSeq d₀ ≤ vv.getD (dotActor d₀).toNat 0
    · rw [if_pos h2] at hd ⊢
      exact ih vv hs'.2 hact' d hd
    · rw [if_neg h2] at hd ⊢
      by_cases h3 : dotSeq d₀ - vv.getD (dotActor d₀).toNat 0 = 1
      · rw [if_pos h3] at hd ⊢
        have := ih (vv.setIfInBounds (dotActor d₀).toNat (dotSeq d₀)) hs'.2
          (by intro d' hd'; rw [Array.size_setIfInBounds]; exact hact' d' hd') d hd
        rw [Array.size_setIfInBounds] at this
        exact this
      · rw [if_neg h3] at hd ⊢
        rcases List.mem_cons.mp hd with he | he
        · rw [he]
          refine ⟨h1, ?_⟩
          have hgap : (vv.getD (dotActor d₀).toNat 0).toNat + 1 < (dotSeq d₀).toNat := by
            have hne : ¬ (dotSeq d₀).toNat = (vv.getD (dotActor d₀).toNat 0).toNat + 1 :=
              fun h => h3 ((extends_iff _ _ h2).mpr h)
            rw [UInt64.le_iff_toNat_le] at h2
            omega
          have hfrozen := compactL_frozen (dotActor d₀).toNat l vv (by
            intro d' hd' ha'
            have hlt := dot_lt_seq d₀ d' (hs'.1 d' hd') (UInt32.toNat.inj ha'.symm)
            rw [UInt64.lt_iff_toNat_lt] at hlt
            omega)
          show ((compactL vv l).1.getD (dotActor d₀).toNat 0).toNat + 1 < (dotSeq d₀).toNat
          rw [hfrozen]; exact hgap
        · exact ih vv hs'.2 hact' d he

theorem maxJoin_le (x y m : UInt64) (hx : x ≤ m) (hy : y ≤ m) : maxJoin x y ≤ m := by
  unfold maxJoin; split <;> assumption

theorem dotsJoinState_vv_size (a b : DotsState) : (dotsJoinState a b).vv.size = a.vv.size := by
  show (compactL _ _).1.size = _
  rw [compactL_size, vvJoin_size]

/-- **The join of valid states is valid.** -/
theorem dotsJoinState_valid (a b : DotsState) (va : DotsValid a) (vb : DotsValid b)
    (hv : a.vv.size = b.vv.size) : DotsValid (dotsJoinState a b) where
  entries_sorted := dotsJoin_sorted _ _ _ _ va.entries_sorted vb.entries_sorted
  cloud_sorted := List.Pairwise.sublist (compactL_sublist _ _)
    (gsetUnion_valid _ _ va.cloud_sorted vb.cloud_sorted)
  actors := by rw [dotsJoinState_vv_size]; exact va.actors
  seqs := by
    intro k hk
    rw [dotsJoinState_vv_size] at hk
    refine compactL_seqs _ _ ?_ k (by rw [vvJoin_size]; exact hk)
    intro k hk
    rw [vvJoin_size] at hk
    rw [vvJoin_getD _ _ k hk]
    exact maxJoin_le _ _ _ (va.seqs k hk) (vb.seqs k (by omega))
  compact := by
    intro d hd
    have := compactL_compact (gsetUnion a.cloud b.cloud) (vvJoin a.vv b.vv)
      (gsetUnion_valid _ _ va.cloud_sorted vb.cloud_sorted) (by
        intro d' hd'
        rw [vvJoin_size]
        rcases (gsetUnion_mem _ _ d').mp hd' with h | h
        · exact (va.compact d' h).1
        · rw [hv]; exact (vb.compact d' h).1) d hd
    rw [vvJoin_size] at this
    rw [dotsJoinState_vv_size]
    exact this

/-! ## Dots: the join is the model's join -/

/-- A packed dot as the model's `(actor, seq)`. -/
def dotOf (w : UInt64) : Dot := ((dotActor w).toNat, (dotSeq w).toNat)

theorem dotOf_inj (w w' : UInt64) (h : dotOf w = dotOf w') : w = w' :=
  dot_inj w w' (UInt32.toNat.inj (congrArg Prod.fst h)) (UInt64.toNat.inj (congrArg Prod.snd h))

/-- The abstraction of a dot-store layout: its entries `(key, dot)` and the
dots its context holds, as a `DotStore` of the model. -/
def dotsOf (s : DotsState) : DotStore UInt64 where
  entries := fun e => ∃ x, x ∈ s.entries ∧ (x.key, dotOf x.dot) = e
  ctx := fun d => ∃ w, dotOf w = d ∧ ctxHas s.vv s.cloud w

theorem entry_inj (x y : Dotted) (h : (x.key, dotOf x.dot) = (y.key, dotOf y.dot)) : x = y := by
  have hk : x.key = y.key := congrArg Prod.fst h
  have hd : x.dot = y.dot := dotOf_inj _ _ (congrArg Prod.snd h)
  cases x; cases y; simp only [Dotted.mk.injEq]; exact ⟨hk, hd⟩

theorem dotsOf_ctx (s : DotsState) (w : UInt64) : (dotsOf s).ctx (dotOf w) ↔ ctxHas s.vv s.cloud w := by
  constructor
  · rintro ⟨w', hw', h⟩
    rw [← dotOf_inj _ _ hw']; exact h
  · intro h; exact ⟨w, rfl, h⟩

theorem covers_false (s : DotsState) (w : UInt64) : s.covers w = false ↔ ¬ ctxHas s.vv s.cloud w := by
  unfold DotsState.covers; exact decide_eq_false_iff_not

/-- **`dotsJoinState` is the join of the dot-store model** (`DotStore.join`):
an entry survives when both sides hold it, or one side holds it and the
other side's context does not contain its dot; the contexts are united. For
states with sorted entries and vectors of one length. -/
theorem dotsJoinState_refines (a b : DotsState) (sa : EntriesSorted a.entries)
    (sb : EntriesSorted b.entries) (hv : a.vv.size = b.vv.size) :
    dotsOf (dotsJoinState a b) = DotStore.join (dotsOf a) (dotsOf b) := by
  apply DotStore.ext
  · intro e
    show (∃ x, x ∈ dotsJoin a.covers b.covers a.entries b.entries ∧ (x.key, dotOf x.dot) = e) ↔
      ((dotsOf a).entries e ∧ (dotsOf b).entries e) ∨
      ((dotsOf a).entries e ∧ ¬ (dotsOf b).ctx e.2) ∨ ((dotsOf b).entries e ∧ ¬ (dotsOf a).ctx e.2)
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases (dotsJoin_mem _ _ _ _ sa sb x).mp hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨⟨x, h1, rfl⟩, ⟨x, h2, rfl⟩⟩
      · exact Or.inr (Or.inl ⟨⟨x, h1, rfl⟩, fun h =>
          (covers_false b x.dot).mp h2 ((dotsOf_ctx b x.dot).mp h)⟩)
      · exact Or.inr (Or.inr ⟨⟨x, h1, rfl⟩, fun h =>
          (covers_false a x.dot).mp h2 ((dotsOf_ctx a x.dot).mp h)⟩)
    · rintro (⟨⟨x, hx, rfl⟩, ⟨y, hy, hxy⟩⟩ | ⟨⟨x, hx, rfl⟩, hn⟩ | ⟨⟨x, hx, rfl⟩, hn⟩)
      · have : y = x := entry_inj y x hxy
        rw [this] at hy
        exact ⟨x, (dotsJoin_mem _ _ _ _ sa sb x).mpr (Or.inl ⟨hx, hy⟩), rfl⟩
      · exact ⟨x, (dotsJoin_mem _ _ _ _ sa sb x).mpr (Or.inr (Or.inl ⟨hx,
          (covers_false b x.dot).mpr (fun h => hn ((dotsOf_ctx b x.dot).mpr h))⟩)), rfl⟩
      · exact ⟨x, (dotsJoin_mem _ _ _ _ sa sb x).mpr (Or.inr (Or.inr ⟨hx,
          (covers_false a x.dot).mpr (fun h => hn ((dotsOf_ctx a x.dot).mpr h))⟩)), rfl⟩
  · intro d
    show (∃ w, dotOf w = d ∧ ctxHas (dotsJoinState a b).vv (dotsJoinState a b).cloud w) ↔
      (∃ w, dotOf w = d ∧ ctxHas a.vv a.cloud w) ∨ (∃ w, dotOf w = d ∧ ctxHas b.vv b.cloud w)
    have hw : ∀ w, ctxHas (dotsJoinState a b).vv (dotsJoinState a b).cloud w ↔
        ctxHas a.vv a.cloud w ∨ ctxHas b.vv b.cloud w := by
      intro w
      show ctxHas (compactL _ _).1 (compactL _ _).2 w ↔ _
      rw [compactL_ctxHas, join_ctxHas _ _ _ _ hv]
    constructor
    · rintro ⟨w, hd, h⟩
      rcases (hw w).mp h with h | h
      · exact Or.inl ⟨w, hd, h⟩
      · exact Or.inr ⟨w, hd, h⟩
    · rintro (⟨w, hd, h⟩ | ⟨w, hd, h⟩)
      · exact ⟨w, hd, (hw w).mpr (Or.inl h)⟩
      · exact ⟨w, hd, (hw w).mpr (Or.inr h)⟩

/-! ## Dots: valid layouts are canonical -/

theorem seq_max_toNat : DOT_SEQ_MAX.toNat = 281474976710655 := rfl

/-- Between valid states of one vector length, a context that holds at
least the dots of another has a vector at least as long, actor by actor. -/
theorem ctx_vv_le (a b : DotsState) (va : DotsValid a) (vb : DotsValid b)
    (hsize : a.vv.size = b.vv.size)
    (h : ∀ w, ctxHas a.vv a.cloud w → ctxHas b.vv b.cloud w) :
    ∀ k, k < a.vv.size → (a.vv.getD k 0).toNat ≤ (b.vv.getD k 0).toNat := by
  intro k hk
  apply Nat.le_of_not_lt
  intro hlt
  have hamax := va.seqs k hk
  rw [UInt64.le_iff_toNat_le, seq_max_toNat] at hamax
  have hact : (k.toUInt32).toNat = k := toNat_len32 k (by have := va.actors; omega)
  have hs : (b.vv.getD k 0 + 1).toNat = (b.vv.getD k 0).toNat + 1 := toNat_succ64 _ (by omega)
  obtain ⟨h1, h2⟩ := dot_pack_fields k.toUInt32 (b.vv.getD k 0 + 1)
    (by rw [UInt32.lt_iff_toNat_lt, hact]; have := va.actors
        show k < 65536; omega)
    (by rw [UInt64.le_iff_toNat_le, hs, seq_max_toNat]; omega)
  have hA : ctxHas a.vv a.cloud ((k.toUInt32.toUInt64 <<< (48 : UInt64)) ||| (b.vv.getD k 0 + 1)) := by
    refine Or.inl ⟨by rw [h1, hact]; exact hk, ?_⟩
    rw [h2, h1, hact, UInt64.le_iff_toNat_le, hs]; omega
  rcases h _ hA with ⟨_, hle⟩ | hmem
  · rw [h2, h1, hact, UInt64.le_iff_toNat_le, hs] at hle; omega
  · have := (vb.compact _ hmem).2
    rw [h1, hact, h2, hs] at this; omega

/-- **Valid layouts are canonical**: two valid states of one vector length
that denote the same model state are the same entries, the same vector and
the same cloud. -/
theorem dotsOf_inj (a b : DotsState) (va : DotsValid a) (vb : DotsValid b)
    (hsize : a.vv.size = b.vv.size) (h : dotsOf a = dotsOf b) : a = b := by
  have hctx : ∀ w, ctxHas a.vv a.cloud w ↔ ctxHas b.vv b.cloud w := by
    intro w; rw [← dotsOf_ctx, ← dotsOf_ctx, h]
  have hvv : a.vv = b.vv := by
    apply ext_getD hsize
    intro k hk
    exact UInt64.toNat.inj (Nat.le_antisymm
      (ctx_vv_le a b va vb hsize (fun w => (hctx w).mp) k hk)
      (ctx_vv_le b a vb va hsize.symm (fun w => (hctx w).mpr) k (by omega)))
  have hcl : ∀ (x y : DotsState), DotsValid x → x.vv = y.vv →
      (∀ w, ctxHas x.vv x.cloud w → ctxHas y.vv y.cloud w) → ∀ w, w ∈ x.cloud → w ∈ y.cloud := by
    intro x y vx hxy hsub w hw
    rcases hsub w (Or.inr hw) with ⟨_, hle⟩ | hmem
    · have := (vx.compact w hw).2
      rw [← hxy, UInt64.le_iff_toNat_le] at hle
      omega
    · exact hmem
  have hcloud : a.cloud = b.cloud :=
    Sorted.ext (· < ·) (fun x => UInt64.lt_irrefl x) (fun _ _ _ => UInt64.lt_trans) a.cloud b.cloud
      va.cloud_sorted vb.cloud_sorted
      (fun w => ⟨hcl a b va hvv (fun w => (hctx w).mp) w, hcl b a vb hvv.symm (fun w => (hctx w).mpr) w⟩)
  have hen : ∀ (x y : DotsState), dotsOf x = dotsOf y → ∀ e, e ∈ x.entries → e ∈ y.entries := by
    intro x y hxy e he
    have hin : (dotsOf x).entries (e.key, dotOf e.dot) := ⟨e, he, rfl⟩
    rw [hxy] at hin
    obtain ⟨e', he', heq⟩ := hin
    rw [← entry_inj e' e heq]; exact he'
  have hentries : a.entries = b.entries :=
    Sorted.ext (fun x y : Dotted => dottedLess x y = true) dottedLess_irrefl dottedLess_trans
      a.entries b.entries va.entries_sorted vb.entries_sorted
      (fun e => ⟨hen a b h e, hen b a h.symm e⟩)
  cases a; cases b
  simp only [DotsState.mk.injEq]
  exact ⟨hentries, hvv, hcloud⟩

theorem dotsJoinState_comm (a b : DotsState) (va : DotsValid a) (vb : DotsValid b)
    (hv : a.vv.size = b.vv.size) : dotsJoinState a b = dotsJoinState b a := by
  apply dotsOf_inj _ _ (dotsJoinState_valid a b va vb hv) (dotsJoinState_valid b a vb va hv.symm)
    (by rw [dotsJoinState_vv_size, dotsJoinState_vv_size, hv])
  rw [dotsJoinState_refines a b va.entries_sorted vb.entries_sorted hv,
    dotsJoinState_refines b a vb.entries_sorted va.entries_sorted hv.symm, DotStore.join_comm]

theorem dotsJoinState_assoc (a b c : DotsState) (va : DotsValid a) (vb : DotsValid b)
    (vc : DotsValid c) (hab : a.vv.size = b.vv.size) (hbc : b.vv.size = c.vv.size) :
    dotsJoinState (dotsJoinState a b) c = dotsJoinState a (dotsJoinState b c) := by
  have vab := dotsJoinState_valid a b va vb hab
  have vbc := dotsJoinState_valid b c vb vc hbc
  have h1 : (dotsJoinState a b).vv.size = c.vv.size := by rw [dotsJoinState_vv_size, hab, hbc]
  have h2 : a.vv.size = (dotsJoinState b c).vv.size := by rw [dotsJoinState_vv_size, hab]
  apply dotsOf_inj _ _ (dotsJoinState_valid _ c vab vc h1) (dotsJoinState_valid a _ va vbc h2)
    (by rw [dotsJoinState_vv_size, dotsJoinState_vv_size, dotsJoinState_vv_size])
  rw [dotsJoinState_refines _ c vab.entries_sorted vc.entries_sorted h1,
    dotsJoinState_refines a b va.entries_sorted vb.entries_sorted hab,
    dotsJoinState_refines a _ va.entries_sorted vbc.entries_sorted h2,
    dotsJoinState_refines b c vb.entries_sorted vc.entries_sorted hbc, DotStore.join_assoc]

theorem dotsJoinState_idem (a : DotsState) (va : DotsValid a) : dotsJoinState a a = a := by
  apply dotsOf_inj _ _ (dotsJoinState_valid a a va va rfl) va (dotsJoinState_vv_size a a)
  rw [dotsJoinState_refines a a va.entries_sorted va.entries_sorted rfl, DotStore.join_idem]

/-- **The extracted dot-store merge is a join-semilattice on valid states**
of one vector length `n`: by `dots_merge_spec` the live state `dots_merge`
leaves is `dotsJoinState` of its sources, so `Semilattice.converges`
applies to it — for the add-wins set, the remove-wins set, the multi-value
register, the flags and the observed-remove map, which all merge with
`dots_merge`. -/
def dotsMergeLattice (n : Nat) : Semilattice { s : DotsState // DotsValid s ∧ s.vv.size = n } where
  join := fun x y => ⟨dotsJoinState x.1 y.1,
    dotsJoinState_valid x.1 y.1 x.2.1 y.2.1 (by rw [x.2.2, y.2.2]),
    by rw [dotsJoinState_vv_size]; exact x.2.2⟩
  comm := fun x y => Subtype.ext (dotsJoinState_comm x.1 y.1 x.2.1 y.2.1 (by rw [x.2.2, y.2.2]))
  assoc := fun x y z => Subtype.ext (dotsJoinState_assoc x.1 y.1 z.1 x.2.1 y.2.1 z.2.1
    (by rw [x.2.2, y.2.2]) (by rw [y.2.2, z.2.2]))
  idem := fun x => Subtype.ext (dotsJoinState_idem x.1 x.2.1)

/-! ## Dots: the extracted merge refines the model -/

/-- The state three source spans hold. -/
abbrev stateOf (entries : Array Dotted) (vv cloud : Array UInt64) : DotsState :=
  ⟨entries.toList, vv, cloud.toList⟩

/-- The live state of a destination after a merge that returned the sizes
`n` and `c`. -/
def liveState (out : Array Dotted) (n : UInt32) (vv cloud : Array UInt64) (c : UInt32) : DotsState :=
  ⟨out.toList.take n.toNat, vv, cloud.toList.take c.toNat⟩

/-- **`dots_merge` refines the model.** For valid sources, three vectors of
one length, lengths inside the 32-bit span range, an entry join that fits
the destination, a cloud union that fits the destination cloud, and fuel
above the source lengths, the extracted merge returns `Ok`; the live state
it leaves is valid and denotes `DotStore.join` of the two source states; the
destinations keep their lengths and the entries past the count are as they
were. -/
theorem dots_merge_refines (dst a b : Array Dotted)
    (dst_vv dst_cloud a_vv a_cloud b_vv b_cloud : Array UInt64)
    (hd : dst.size < 2 ^ 32) (ha : a.size < 2 ^ 32) (hb : b.size < 2 ^ 32)
    (hdc : dst_cloud.size < 2 ^ 32) (hac : a_cloud.size < 2 ^ 32) (hbc : b_cloud.size < 2 ^ 32)
    (hdv : dst_vv.size < 2 ^ 32) (hav : a_vv.size = dst_vv.size) (hbv : b_vv.size = dst_vv.size)
    (va : DotsValid (stateOf a a_vv a_cloud)) (vb : DotsValid (stateOf b b_vv b_cloud))
    (hcapE : (dotsJoinState (stateOf a a_vv a_cloud) (stateOf b b_vv b_cloud)).entries.length ≤ dst.size)
    (hcapC : (gsetUnion a_cloud.toList b_cloud.toList).length ≤ dst_cloud.size)
    (fuel : Nat)
    (hf : a.size + b.size + a_cloud.size + b_cloud.size + dst_vv.size + 1 < fuel) :
    ∃ s out out_vv out_cloud,
      dots_merge dst dst_vv dst_cloud a a_vv a_cloud b b_vv b_cloud fuel =
        some (.Ok s, out, out_vv, out_cloud) ∧
      out.size = dst.size ∧ out_vv.size = dst_vv.size ∧ out_cloud.size = dst_cloud.size ∧
      out.toList.drop s.count.toNat = dst.toList.drop s.count.toNat ∧
      liveState out s.count out_vv out_cloud s.cloud =
        dotsJoinState (stateOf a a_vv a_cloud) (stateOf b b_vv b_cloud) ∧
      DotsValid (liveState out s.count out_vv out_cloud s.cloud) ∧
      dotsOf (liveState out s.count out_vv out_cloud s.cloud) =
        DotStore.join (dotsOf (stateOf a a_vv a_cloud)) (dotsOf (stateOf b b_vv b_cloud)) := by
  have hspec := dots_merge_spec dst a b dst_vv dst_cloud a_vv a_cloud b_vv b_cloud hd ha hb hdc hac
    hbc hdv hav hbv va.cloud_sorted vb.cloud_sorted fuel hf
  have hfit : (dotsJoinState (stateOf a a_vv a_cloud) (stateOf b b_vv b_cloud)).entries.length ≤ dst.size ∧
      (gsetUnion a_cloud.toList b_cloud.toList).length ≤ dst_cloud.size := ⟨hcapE, hcapC⟩
  simp only [] at hspec
  rw [if_pos hfit] at hspec
  obtain ⟨out_cloud, heq, hsize, htake⟩ := hspec
  have hvsz : a_vv.size = b_vv.size := by rw [hav, hbv]
  have hclen : (dotsJoinState (stateOf a a_vv a_cloud) (stateOf b b_vv b_cloud)).cloud.length ≤
      dst_cloud.size := Nat.le_trans (List.Sublist.length_le (compactL_sublist _ _)) hcapC
  have hn := toNat_len32 _ (Nat.lt_of_le_of_lt hcapE hd)
  have hc := toNat_len32 _ (Nat.lt_of_le_of_lt hclen hdc)
  have hlive : liveState (splice dst 0 (dotsJoinState (stateOf a a_vv a_cloud)
        (stateOf b b_vv b_cloud)).entries)
      (dotsJoinState (stateOf a a_vv a_cloud) (stateOf b b_vv b_cloud)).entries.length.toUInt32
      (dotsJoinState (stateOf a a_vv a_cloud) (stateOf b b_vv b_cloud)).vv out_cloud
      (dotsJoinState (stateOf a a_vv a_cloud) (stateOf b b_vv b_cloud)).cloud.length.toUInt32 =
      dotsJoinState (stateOf a a_vv a_cloud) (stateOf b b_vv b_cloud) := by
    unfold liveState
    rw [hn, hc, splice_take, htake]
  refine ⟨_, _, _, _, heq, splice_size _ _ _ (by rw [Nat.zero_add]; exact hcapE), ?_, hsize, ?_,
    hlive, ?_, ?_⟩
  · rw [dotsJoinState_vv_size]; exact hav
  · show (splice dst 0 _).toList.drop (Nat.toUInt32 _).toNat = dst.toList.drop (Nat.toUInt32 _).toNat
    rw [hn, splice_drop]
  · rw [hlive]; exact dotsJoinState_valid _ _ va vb hvsz
  · rw [hlive]; exact dotsJoinState_refines _ _ va.entries_sorted vb.entries_sorted hvsz

/-- A successful run of the extracted `dots_merge` on the sources `a` and
`b` that left the live state `S`: some destination and fuel, with the
lengths inside the 32-bit span range, the three vectors of one length and
the fuel above the source lengths. -/
def DotsRun (a : Array Dotted) (a_vv a_cloud : Array UInt64) (b : Array Dotted)
    (b_vv b_cloud : Array UInt64) (S : DotsState) : Prop :=
  ∃ (dst : Array Dotted) (dst_vv dst_cloud : Array UInt64) (fuel : Nat) (s : DotSize)
    (out : Array Dotted) (out_vv out_cloud : Array UInt64),
    dst.size < 2 ^ 32 ∧ a.size < 2 ^ 32 ∧ b.size < 2 ^ 32 ∧ dst_cloud.size < 2 ^ 32 ∧
    a_cloud.size < 2 ^ 32 ∧ b_cloud.size < 2 ^ 32 ∧ dst_vv.size < 2 ^ 32 ∧
    a_vv.size = dst_vv.size ∧ b_vv.size = dst_vv.size ∧
    a.size + b.size + a_cloud.size + b_cloud.size + dst_vv.size + 1 < fuel ∧
    dots_merge dst dst_vv dst_cloud a a_vv a_cloud b b_vv b_cloud fuel =
      some (.Ok s, out, out_vv, out_cloud) ∧
    S = liveState out s.count out_vv out_cloud s.cloud

/-- **What a successful merge left is the join**, whatever the destination:
for strictly increasing source clouds. -/
theorem dots_run_eq (a : Array Dotted) (a_vv a_cloud : Array UInt64) (b : Array Dotted)
    (b_vv b_cloud : Array UInt64) (S : DotsState) (sa : a_cloud.toList.Pairwise (· < ·))
    (sb : b_cloud.toList.Pairwise (· < ·)) (h : DotsRun a a_vv a_cloud b b_vv b_cloud S) :
    S = dotsJoinState (stateOf a a_vv a_cloud) (stateOf b b_vv b_cloud) ∧ a_vv.size = b_vv.size := by
  obtain ⟨dst, dst_vv, dst_cloud, fuel, s, out, out_vv, out_cloud, hd, ha, hb, hdc, hac, hbc, hdv,
    hav, hbv, hf, hrun, hS⟩ := h
  refine ⟨?_, by rw [hav, hbv]⟩
  have hspec := dots_merge_spec dst a b dst_vv dst_cloud a_vv a_cloud b_vv b_cloud hd ha hb hdc hac
    hbc hdv hav hbv sa sb fuel hf
  simp only [] at hspec
  split at hspec
  · rename_i hfit
    obtain ⟨oc, heq, _, htake⟩ := hspec
    rw [heq] at hrun
    simp only [Option.some.injEq, Prod.mk.injEq, Result_DotSize_Error.Ok.injEq] at hrun
    obtain ⟨hs, hout, hvv, hcl⟩ := hrun
    have hclen : (dotsJoinState (stateOf a a_vv a_cloud) (stateOf b b_vv b_cloud)).cloud.length ≤
        dst_cloud.size := Nat.le_trans (List.Sublist.length_le
      (compactL_sublist (gsetUnion a_cloud.toList b_cloud.toList) (vvJoin a_vv b_vv))) hfit.2
    have hn := toNat_len32 _ (Nat.lt_of_le_of_lt hfit.1 hd)
    have hc := toNat_len32 _ (Nat.lt_of_le_of_lt hclen hdc)
    rw [hS, ← hs, ← hout, ← hvv, ← hcl]
    unfold liveState
    simp only []
    rw [hn, hc, splice_take, htake]
  · rw [hspec] at hrun
    simp at hrun

/-- **The extracted merge is commutative** on valid states: two successful
runs with the sources in either order leave the same live state. -/
theorem dots_merge_comm (a : Array Dotted) (a_vv a_cloud : Array UInt64) (b : Array Dotted)
    (b_vv b_cloud : Array UInt64) (S T : DotsState)
    (va : DotsValid (stateOf a a_vv a_cloud)) (vb : DotsValid (stateOf b b_vv b_cloud))
    (h₁ : DotsRun a a_vv a_cloud b b_vv b_cloud S) (h₂ : DotsRun b b_vv b_cloud a a_vv a_cloud T) :
    S = T := by
  obtain ⟨hS, hv⟩ := dots_run_eq _ _ _ _ _ _ S va.cloud_sorted vb.cloud_sorted h₁
  obtain ⟨hT, _⟩ := dots_run_eq _ _ _ _ _ _ T vb.cloud_sorted va.cloud_sorted h₂
  rw [hS, hT]
  exact dotsJoinState_comm _ _ va vb hv

/-- **The extracted merge is idempotent** on valid states: a successful
merge of a state with itself leaves that state. -/
theorem dots_merge_idem (a : Array Dotted) (a_vv a_cloud : Array UInt64) (S : DotsState)
    (va : DotsValid (stateOf a a_vv a_cloud)) (h : DotsRun a a_vv a_cloud a a_vv a_cloud S) :
    S = stateOf a a_vv a_cloud := by
  rw [(dots_run_eq _ _ _ _ _ _ S va.cloud_sorted va.cloud_sorted h).1]
  exact dotsJoinState_idem _ va

/-- **The extracted merge is associative** on valid states. Merge `a` with
`b` and the result with `c`, or `b` with `c` and `a` with the result: when
the four runs succeed, whatever the destinations, the two final live states
are equal. `x` and `y` hold the intermediate live states handed on. -/
theorem dots_merge_assoc (a : Array Dotted) (a_vv a_cloud : Array UInt64) (b : Array Dotted)
    (b_vv b_cloud : Array UInt64) (c : Array Dotted) (c_vv c_cloud : Array UInt64)
    (x : Array Dotted) (x_vv x_cloud : Array UInt64) (y : Array Dotted) (y_vv y_cloud : Array UInt64)
    (S₁ S₂ S₃ S₄ : DotsState)
    (va : DotsValid (stateOf a a_vv a_cloud)) (vb : DotsValid (stateOf b b_vv b_cloud))
    (vc : DotsValid (stateOf c c_vv c_cloud))
    (h₁ : DotsRun a a_vv a_cloud b b_vv b_cloud S₁) (hx : stateOf x x_vv x_cloud = S₁)
    (h₂ : DotsRun x x_vv x_cloud c c_vv c_cloud S₂)
    (h₃ : DotsRun b b_vv b_cloud c c_vv c_cloud S₃) (hy : stateOf y y_vv y_cloud = S₃)
    (h₄ : DotsRun a a_vv a_cloud y y_vv y_cloud S₄) : S₂ = S₄ := by
  obtain ⟨e₁, hab⟩ := dots_run_eq _ _ _ _ _ _ S₁ va.cloud_sorted vb.cloud_sorted h₁
  obtain ⟨e₃, hbc⟩ := dots_run_eq _ _ _ _ _ _ S₃ vb.cloud_sorted vc.cloud_sorted h₃
  have vx : DotsValid (stateOf x x_vv x_cloud) := by
    rw [hx, e₁]; exact dotsJoinState_valid _ _ va vb hab
  have vy : DotsValid (stateOf y y_vv y_cloud) := by
    rw [hy, e₃]; exact dotsJoinState_valid _ _ vb vc hbc
  obtain ⟨e₂, _⟩ := dots_run_eq _ _ _ _ _ _ S₂ vx.cloud_sorted vc.cloud_sorted h₂
  obtain ⟨e₄, _⟩ := dots_run_eq _ _ _ _ _ _ S₄ va.cloud_sorted vy.cloud_sorted h₄
  rw [e₂, e₄, hx, hy, e₁, e₃]
  exact dotsJoinState_assoc _ _ _ va vb vc hab hbc

end Oak.Stdlib.Crdt.MergeRefinement
