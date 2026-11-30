import Oak.Stdlib.CrdtSeqIndexRefinement
import Oak.Stdlib.CrdtSeqApplyRefinement

/-!
# Oak.Stdlib.CrdtSeqMergeRefinement — `seq_merge` of `stdlib/crdt_seq.oak`

The extracted `seq_merge` (`CrdtExtracted.lean`) against the union of the
node sets, and what the union keeps.

* `seqUnion la lb` is the two-pointer union of two id-sorted node lists as
  the loops compute it, and `seqJoin` the record `seq_join` makes of two
  nodes of one id. **`seq_merge_spec`**: for vectors of the destination
  vector's length, the merge answers `Ok` with the length of the union,
  stores the union at the front of the destination and the pointwise
  maximum in the vector, exactly when the union fits; otherwise `Full`
  with both destinations untouched. The loops are those of
  `lwwset_merge` (`CrdtMergeRefinement.lean`) on another record.
* **`seqUnion_refines`**: on sorted lists the union holds, under each id,
  the node of the side that holds it or `seqJoin` of the two
  (`seqOf`, `joinOpt`). So the union is commutative, associative and
  idempotent on sorted lists (`seqUnion_comm`, `seqUnion_assoc`,
  `seqUnion_idem`), with no hypothesis on the records: `seqJoin` is a
  join on any input.
* `Agree la lb`: nodes of one id in the two lists agree in everything but
  the deleted bit. Then `seqJoin` of two such nodes is the first with the
  deleted bits OR-ed (`seqJoin_agree`), and **`seq_merge_valid`**: the
  merge of two states that satisfy `SeqValid` and agree, whose union fits
  the destination and has at most `SEQ_SLOT` nodes, answers `Ok`; the
  live nodes are the union; the state satisfies `SeqValid` for the
  pointwise maximum of the vectors; and it is a tree when both sources
  are (`rooted_union`).
* **`seq_merge_index`**: such a merge of two trees followed by
  `seq_index` leaves a state that satisfies `SeqValid`, `Indexed` and
  `Depths`, and `seq_index` answers the length of the document of the
  union. **`seq_merge_comm`**: the merges in the two orders leave the
  same live nodes and the same vector, so the same document: replicas
  that have exchanged their states read the same sequence.
  `seq_merge_idem`: merging a state with itself leaves its nodes.

Preconditions the code does not check: agreement (`seq_merge_disagree`,
`CrdtSeqRefinement.lean`, is a kernel-checked instance without it), and
that the union has at most `SEQ_SLOT` (`2^31 - 1`) nodes, which
`seq_valid` requires of every state and `seq_merge` does not test
(`seq_merge_oversize`).

`seq_merge_stale_index` is a kernel-checked run of `seq_merge` after
which the index built before it still passes the header test of the reads
and is wrong: the merge changed a deleted bit and no count.

**Not proved here:** associativity as a statement about three calls of
`seq_merge` (it is `seqUnion_assoc` on the live nodes that
`seq_merge_spec` gives); the merge of states that are valid but not
trees, beyond `SeqValid` of the result.
-/

set_option autoImplicit false
set_option maxRecDepth 8000

namespace Oak.Stdlib.Crdt.SeqRefinement

open Oak.Stdlib.Crdt.MergeRefinement
open Oak.Stdlib.Crdt.MutatorRefinement

/-! ## The two-pointer union -/

/-- The record two sides holding one id merge to (`seq_join`): the
fieldwise maximum, with the flags OR-ed. -/
def seqJoin (x y : SeqNode) : SeqNode :=
  { id_ := x.id_, parent := maxJoin x.parent y.parent, right := maxJoin x.right y.right,
    value := maxJoin x.value y.value, flags := x.flags ||| y.flags }

theorem seq_join_eq (x y : SeqNode) (fuel : Nat) : seq_join x y fuel = some (seqJoin x y) := by
  unfold seq_join seqJoin
  simp only [max_merge_eq, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

/-- The union of two id-sorted node lists as the loops of
`seq_union_into` compute it: the smaller key first, and one merged
record for an id both lists hold. -/
def seqUnion : List SeqNode → List SeqNode → List SeqNode
  | [], lb => lb
  | x :: la, [] => x :: la
  | x :: la, y :: lb =>
    if x.id_ < y.id_ then x :: seqUnion la (y :: lb)
    else if y.id_ < x.id_ then y :: seqUnion (x :: la) lb
    else seqJoin x y :: seqUnion la lb
termination_by la lb => la.length + lb.length

theorem seqUnion_nil_right (la : List SeqNode) : seqUnion la [] = la := by
  cases la <;> simp [seqUnion]

theorem seqUnion_length_le (la lb : List SeqNode) :
    (seqUnion la lb).length ≤ la.length + lb.length := by
  fun_induction seqUnion la lb <;> simp_all <;> omega

/-- The first loop of `seq_union_into`: it runs until one side is used up,
and what it has stored followed by the two remainders is the union. -/
theorem seq_union_loop1 (a b : Array SeqNode) (ha : a.size < 2 ^ 32) (hb : b.size < 2 ^ 32)
    (fuel : Nat) : ∀ (dst : Array SeqNode) (i j k : UInt32),
    i.toNat ≤ a.size → j.toNat ≤ b.size → dst.size < 2 ^ 32 →
    k.toNat + (seqUnion (a.toList.drop i.toNat) (b.toList.drop j.toNat)).length ≤ dst.size →
    (a.size - i.toNat) + (b.size - j.toNat) < fuel →
    ∃ dst' i' j' k', seq_union_into.loop1 dst a b i j k fuel = some (dst', i', j', k') ∧
      i'.toNat ≤ a.size ∧ j'.toNat ≤ b.size ∧ (i'.toNat = a.size ∨ j'.toNat = b.size) ∧
      dst'.size = dst.size ∧
      k'.toNat + (a.size - i'.toNat) + (b.size - j'.toNat) =
        k.toNat + (seqUnion (a.toList.drop i.toNat) (b.toList.drop j.toNat)).length ∧
      splice dst' k'.toNat (a.toList.drop i'.toNat ++ b.toList.drop j'.toNat) =
        splice dst k.toNat (seqUnion (a.toList.drop i.toNat) (b.toList.drop j.toNat)) := by
  induction fuel with
  | zero => intro dst i j k _ _ _ _ hf; omega
  | succ fuel ih =>
    intro dst i j k hi hj hd hcap hf
    unfold seq_union_into.loop1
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
      have key : ∀ (w : SeqNode) (i2 j2 : UInt32), i2.toNat ≤ a.size → j2.toNat ≤ b.size →
          seqUnion (a.toList.drop i.toNat) (b.toList.drop j.toNat) =
            w :: seqUnion (a.toList.drop i2.toNat) (b.toList.drop j2.toNat) →
          (a.size - i2.toNat) + (b.size - j2.toNat) < fuel →
          ∃ dst' i' j' k', seq_union_into.loop1 (dst.setIfInBounds k.toNat w) a b i2 j2 (k + 1) fuel =
              some (dst', i', j', k') ∧
            i'.toNat ≤ a.size ∧ j'.toNat ≤ b.size ∧ (i'.toNat = a.size ∨ j'.toNat = b.size) ∧
            dst'.size = dst.size ∧
            k'.toNat + (a.size - i'.toNat) + (b.size - j'.toNat) =
              k.toNat + (seqUnion (a.toList.drop i.toNat) (b.toList.drop j.toNat)).length ∧
            splice dst' k'.toNat (a.toList.drop i'.toNat ++ b.toList.drop j'.toNat) =
              splice dst k.toNat (seqUnion (a.toList.drop i.toNat) (b.toList.drop j.toNat)) := by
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
      have hcc := seqUnion.eq_3 (a.getD i.toNat default) (a.toList.drop (i.toNat + 1))
        (b.getD j.toNat default) (b.toList.drop (j.toNat + 1))
      rw [← ea, ← eb] at hcc
      by_cases hxy : (a.getD i.toNat default).id_ < (b.getD j.toNat default).id_
      · have h1 : decide ((a.getD i.toNat default).id_ < (b.getD j.toNat default).id_) = true := decide_eq_true hxy
        have h2 : decide ((a.getD i.toNat default).id_ ≤ (b.getD j.toNat default).id_) = true :=
          decide_eq_true (UInt64.le_of_lt hxy)
        have h3 : decide ((b.getD j.toNat default).id_ ≤ (a.getD i.toNat default).id_) = false :=
          decide_eq_false (UInt64.not_le.mpr hxy)
        simp only [h1, h2, h3, ↓reduceIte, Bool.false_eq_true, UInt32.add_zero, Option.pure_def,
          Option.bind_eq_bind, Option.bind_some]
        refine key _ (i + 1) j (by omega) hj ?_ (by omega)
        rw [hcc, if_pos hxy, hi1]
      · by_cases hyx : (b.getD j.toNat default).id_ < (a.getD i.toNat default).id_
        · have h1 : decide ((a.getD i.toNat default).id_ < (b.getD j.toNat default).id_) = false := decide_eq_false hxy
          have h2 : decide ((a.getD i.toNat default).id_ ≤ (b.getD j.toNat default).id_) = false :=
            decide_eq_false (UInt64.not_le.mpr hyx)
          have h3 : decide ((b.getD j.toNat default).id_ ≤ (a.getD i.toNat default).id_) = true :=
            decide_eq_true (UInt64.le_of_lt hyx)
          have h4 : decide ((b.getD j.toNat default).id_ < (a.getD i.toNat default).id_) = true :=
            decide_eq_true hyx
          simp only [h1, h2, h3, h4, ↓reduceIte, Bool.false_eq_true, UInt32.add_zero, Option.pure_def,
            Option.bind_eq_bind, Option.bind_some]
          refine key _ i (j + 1) hi (by omega) ?_ (by omega)
          rw [hcc, if_neg hxy, if_pos hyx, hj1]
        · have h1 : decide ((a.getD i.toNat default).id_ < (b.getD j.toNat default).id_) = false := decide_eq_false hxy
          have h2 : decide ((a.getD i.toNat default).id_ ≤ (b.getD j.toNat default).id_) = true :=
            decide_eq_true (UInt64.not_lt.mp hyx)
          have h3 : decide ((b.getD j.toNat default).id_ ≤ (a.getD i.toNat default).id_) = true :=
            decide_eq_true (UInt64.not_lt.mp hxy)
          have h4 : decide ((b.getD j.toNat default).id_ < (a.getD i.toNat default).id_) = false :=
            decide_eq_false hyx
          simp only [h1, h2, h3, h4, ↓reduceIte, Bool.false_eq_true, Option.bind_eq_bind,
            Option.bind_some, seq_join_eq]
          refine key (seqJoin (a.getD i.toNat default) (b.getD j.toNat default)) (i + 1) (j + 1) (by omega) (by omega) ?_ (by omega)
          rw [hcc, if_neg hxy, if_neg hyx, hi1, hj1]
    · have hc' : (decide (i < a.size.toUInt32) && decide (j < b.size.toUInt32)) = false := by
        rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not,
          lt_size_iff a ha, lt_size_iff b hb]
        omega
      simp only [hc', Bool.false_eq_true, ↓reduceIte]
      refine ⟨dst, i, j, k, rfl, hi, hj, by omega, rfl, ?_, ?_⟩
      · by_cases hia : i.toNat = a.size
        · rw [drop_size a i.toNat (by omega)]
          simp [seqUnion]; omega
        · rw [drop_size b j.toNat (by omega), seqUnion_nil_right]
          simp; omega
      · by_cases hia : i.toNat = a.size
        · rw [drop_size a i.toNat (by omega)]
          simp [seqUnion]
        · rw [drop_size b j.toNat (by omega), seqUnion_nil_right]
          simp

/-- The second loop of `seq_union_into` stores what is left of `a`. -/
theorem seq_union_loop2 (a : Array SeqNode) (ha : a.size < 2 ^ 32) (fuel : Nat) :
    ∀ (dst : Array SeqNode) (i k : UInt32),
    i.toNat ≤ a.size → dst.size < 2 ^ 32 → k.toNat + (a.size - i.toNat) ≤ dst.size →
    a.size - i.toNat < fuel →
    ∃ i' k', seq_union_into.loop2 dst a i k fuel =
        some (splice dst k.toNat (a.toList.drop i.toNat), i', k') ∧
      k'.toNat = k.toNat + (a.size - i.toNat) := by
  induction fuel with
  | zero => intro dst i k _ _ _ hf; omega
  | succ fuel ih =>
    intro dst i k hi hd hcap hf
    unfold seq_union_into.loop2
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
theorem seq_union_loop3_eq (fuel : Nat) : ∀ (dst b : Array SeqNode) (j k : UInt32),
    seq_union_into.loop3 dst b j k fuel = seq_union_into.loop2 dst b j k fuel := by
  induction fuel with
  | zero => intro dst b j k; rfl
  | succ fuel ih =>
    intro dst b j k
    unfold seq_union_into.loop3 seq_union_into.loop2
    simp only [ih]

/-- **`seq_union_into` stores the two-pointer union** and returns its
length, when the union fits. -/
theorem seq_union_into_spec (dst a b : Array SeqNode) (hd : dst.size < 2 ^ 32)
    (ha : a.size < 2 ^ 32) (hb : b.size < 2 ^ 32)
    (hcap : (seqUnion a.toList b.toList).length ≤ dst.size)
    (fuel : Nat) (hf : a.size + b.size < fuel) :
    seq_union_into dst a b fuel =
      some ((seqUnion a.toList b.toList).length.toUInt32, splice dst 0 (seqUnion a.toList b.toList)) := by
  obtain ⟨d1, i1, j1, k1, e1, hi1, hj1, hor, hs1, hk1, hsp1⟩ :=
    seq_union_loop1 a b ha hb fuel dst 0 0 0 (by simp) (by simp) hd (by simpa using hcap)
      (by simp; omega)
  simp only [UInt32.toNat_zero, List.drop_zero, Nat.zero_add] at hk1 hsp1
  obtain ⟨i2, k2, e2, hk2⟩ := seq_union_loop2 a ha fuel d1 i1 k1 hi1 (by omega) (by omega) (by omega)
  have hs2 : (splice d1 k1.toNat (a.toList.drop i1.toNat)).size = d1.size :=
    splice_size _ _ _ (by simp; omega)
  have hlen_a : (a.toList.drop i1.toNat).length = a.size - i1.toNat := by simp
  obtain ⟨j3, k3, e3, hk3⟩ := seq_union_loop2 b hb fuel
    (splice d1 k1.toNat (a.toList.drop i1.toNat)) j1 k2 hj1 (by omega) (by omega) (by omega)
  have hout : splice (splice d1 k1.toNat (a.toList.drop i1.toNat)) k2.toNat (b.toList.drop j1.toNat)
      = splice dst 0 (seqUnion a.toList b.toList) := by
    rw [hk2, ← hlen_a, splice_append _ _ _ _ (by simp; omega), hsp1]
  have hk : k3 = (seqUnion a.toList b.toList).length.toUInt32 := by
    apply UInt32.toNat.inj
    rw [hk3, hk2]
    show _ = (UInt32.ofNat _).toNat
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    omega
  unfold seq_union_into
  simp only [Option.bind_eq_bind, e1, Option.bind_some, e2, seq_union_loop3_eq, e3, hout, hk]
  rfl

/-- The counting loop of `seq_union_count` counts the same union. -/
theorem seq_union_count_loop (a b : Array SeqNode) (ha : a.size < 2 ^ 32) (hb : b.size < 2 ^ 32)
    (fuel : Nat) : ∀ (i j : UInt32) (k : UInt64),
    i.toNat ≤ a.size → j.toNat ≤ b.size →
    k.toNat ≤ i.toNat + j.toNat →
    (a.size - i.toNat) + (b.size - j.toNat) < fuel →
    ∃ i' j' k', seq_union_count.loop1 a b i j k fuel = some (i', j', k') ∧
      i'.toNat ≤ a.size ∧ j'.toNat ≤ b.size ∧
      k'.toNat + (a.size - i'.toNat) + (b.size - j'.toNat) =
        k.toNat + (seqUnion (a.toList.drop i.toNat) (b.toList.drop j.toNat)).length := by
  induction fuel with
  | zero => intro i j k _ _ _ hf; omega
  | succ fuel ih =>
    intro i j k hi hj hk hf
    unfold seq_union_count.loop1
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
      have key : ∀ (w : SeqNode) (i2 j2 : UInt32), i2.toNat ≤ a.size → j2.toNat ≤ b.size →
          i.toNat + j.toNat < i2.toNat + j2.toNat →
          seqUnion (a.toList.drop i.toNat) (b.toList.drop j.toNat) =
            w :: seqUnion (a.toList.drop i2.toNat) (b.toList.drop j2.toNat) →
          (a.size - i2.toNat) + (b.size - j2.toNat) < fuel →
          ∃ i' j' k', seq_union_count.loop1 a b i2 j2 (k + 1) fuel = some (i', j', k') ∧
            i'.toNat ≤ a.size ∧ j'.toNat ≤ b.size ∧
            k'.toNat + (a.size - i'.toNat) + (b.size - j'.toNat) =
              k.toNat + (seqUnion (a.toList.drop i.toNat) (b.toList.drop j.toNat)).length := by
        intro w i2 j2 hi2 hj2 hii hu hm
        rw [hu]
        simp only [List.length_cons]
        obtain ⟨i', j', k', heq, h1, h2, h3⟩ := ih i2 j2 (k + 1) hi2 hj2 (by rw [hk1]; omega) hm
        rw [hk1] at h3
        exact ⟨i', j', k', heq, h1, h2, by omega⟩
      have hcc := seqUnion.eq_3 (a.getD i.toNat default) (a.toList.drop (i.toNat + 1))
        (b.getD j.toNat default) (b.toList.drop (j.toNat + 1))
      rw [← ea, ← eb] at hcc
      by_cases hxy : (a.getD i.toNat default).id_ < (b.getD j.toNat default).id_
      · have h2 : decide ((a.getD i.toNat default).id_ ≤ (b.getD j.toNat default).id_) = true :=
          decide_eq_true (UInt64.le_of_lt hxy)
        have h3 : decide ((b.getD j.toNat default).id_ ≤ (a.getD i.toNat default).id_) = false :=
          decide_eq_false (UInt64.not_le.mpr hxy)
        simp only [h2, h3, ↓reduceIte, Bool.false_eq_true, UInt32.add_zero]
        refine key (a.getD i.toNat default) (i + 1) j (by omega) hj (by omega) ?_ (by omega)
        rw [hcc, if_pos hxy, hi1]
      · by_cases hyx : (b.getD j.toNat default).id_ < (a.getD i.toNat default).id_
        · have h2 : decide ((a.getD i.toNat default).id_ ≤ (b.getD j.toNat default).id_) = false :=
            decide_eq_false (UInt64.not_le.mpr hyx)
          have h3 : decide ((b.getD j.toNat default).id_ ≤ (a.getD i.toNat default).id_) = true :=
            decide_eq_true (UInt64.le_of_lt hyx)
          simp only [h2, h3, ↓reduceIte, Bool.false_eq_true, UInt32.add_zero]
          refine key (b.getD j.toNat default) i (j + 1) hi (by omega) (by omega) ?_ (by omega)
          rw [hcc, if_neg hxy, if_pos hyx, hj1]
        · have h2 : decide ((a.getD i.toNat default).id_ ≤ (b.getD j.toNat default).id_) = true :=
            decide_eq_true (UInt64.not_lt.mp hyx)
          have h3 : decide ((b.getD j.toNat default).id_ ≤ (a.getD i.toNat default).id_) = true :=
            decide_eq_true (UInt64.not_lt.mp hxy)
          simp only [h2, h3, ↓reduceIte]
          refine key (seqJoin (a.getD i.toNat default) (b.getD j.toNat default)) (i + 1) (j + 1) (by omega) (by omega) (by omega) ?_ (by omega)
          rw [hcc, if_neg hxy, if_neg hyx, hi1, hj1]
    · have hc' : (decide (i < a.size.toUInt32) && decide (j < b.size.toUInt32)) = false := by
        rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not,
          lt_size_iff a ha, lt_size_iff b hb]
        omega
      simp only [hc', Bool.false_eq_true, ↓reduceIte]
      refine ⟨i, j, k, rfl, hi, hj, ?_⟩
      by_cases hia : i.toNat = a.size
      · rw [drop_size a i.toNat (by omega)]
        simp [seqUnion]; omega
      · rw [drop_size b j.toNat (by omega), seqUnion_nil_right]
        simp; omega

theorem seq_union_count_spec (a b : Array SeqNode) (ha : a.size < 2 ^ 32) (hb : b.size < 2 ^ 32)
    (fuel : Nat) (hf : a.size + b.size < fuel) :
    ∃ c, seq_union_count a b fuel = some c ∧ c.toNat = (seqUnion a.toList b.toList).length := by
  obtain ⟨i', j', k', heq, hi, hj, hk⟩ :=
    seq_union_count_loop a b ha hb fuel 0 0 0 (by simp) (by simp) (by simp) (by simp; omega)
  simp only [UInt32.toNat_zero, List.drop_zero, UInt64.toNat_zero, Nat.zero_add] at hk
  have hle := seqUnion_length_le a.toList b.toList
  simp only [Array.length_toList] at hle
  refine ⟨_, ?_, count_tail a b ha hb i' j' k' hi hj _ hk (by omega)⟩
  unfold seq_union_count
  simp only [Option.bind_eq_bind, heq, Option.bind_some]
  rfl

/-- **`seq_merge` refines the two-pointer union.** For vectors of the
destination vector's length, spans below `2^32` and fuel above the source
lengths, the merge returns `Ok` with the length of the union, the union
stored at the front of the destination nodes and the pointwise maximum of
the vectors, exactly when the union fits; otherwise `Err(.Full)` with
both destinations untouched. -/
theorem seq_merge_spec (dst a b : Array SeqNode) (dvv avv bvv : Array UInt64)
    (hd : dst.size < 2 ^ 32) (ha : a.size < 2 ^ 32) (hb : b.size < 2 ^ 32)
    (hdv : dvv.size < 2 ^ 32) (hav : avv.size = dvv.size) (hbv : bvv.size = dvv.size)
    (fuel : Nat) (hf : a.size + b.size < fuel) (hfv : dvv.size < fuel) :
    seq_merge dst dvv a avv b bvv fuel =
      if (seqUnion a.toList b.toList).length ≤ dst.size then
        some (.Ok (seqUnion a.toList b.toList).length.toUInt32,
          splice dst 0 (seqUnion a.toList b.toList), vvJoin avv bvv)
      else some (.Err .Full, dst, dvv) := by
  have hle := seqUnion_length_le a.toList b.toList
  simp only [Array.length_toList] at hle
  have hvj := frontier_join_into_spec dvv avv bvv hdv hav hbv fuel hfv
  unfold seq_merge
  rw [hav, hbv]
  simp only [bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  by_cases hsum : a.size + b.size ≤ dst.size
  · have hc : decide ((((a.size.toUInt32).toUInt64) + ((b.size.toUInt32).toUInt64)) ≤
        ((dst.size.toUInt32).toUInt64)) = true := decide_eq_true ((sum_fits a b dst ha hb hd).mpr hsum)
    have hcap : (seqUnion a.toList b.toList).length ≤ dst.size := by omega
    simp only [hc, ↓reduceIte, Option.bind_eq_bind, Option.pure_def, Option.bind_some, hvj,
      seq_union_into_spec dst a b hd ha hb hcap fuel hf, if_pos hcap]
  · have hc : decide ((((a.size.toUInt32).toUInt64) + ((b.size.toUInt32).toUInt64)) ≤
        ((dst.size.toUInt32).toUInt64)) = false :=
      decide_eq_false (fun h => hsum ((sum_fits a b dst ha hb hd).mp h))
    obtain ⟨c, hcount, hcn⟩ := seq_union_count_spec a b ha hb fuel hf
    simp only [hc, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind, Option.pure_def,
      Option.bind_some, hcount]
    by_cases hcap : (seqUnion a.toList b.toList).length ≤ dst.size
    · have hc2 : decide (c ≤ ((dst.size.toUInt32).toUInt64)) = true :=
        decide_eq_true ((le_size64 dst hd c).mpr (by omega))
      simp only [hc2, ↓reduceIte, Option.bind_some, hvj,
        seq_union_into_spec dst a b hd ha hb hcap fuel hf, if_pos hcap]
    · have hc2 : decide (c ≤ ((dst.size.toUInt32).toUInt64)) = false :=
        decide_eq_false (fun h => hcap (by have := (le_size64 dst hd c).mp h; omega))
      simp only [hc2, Bool.false_eq_true, ↓reduceIte, if_neg hcap, Option.bind_some]

/-- The live prefix of the destination after a merge that fits is the
union. -/
theorem live_splice (dst : Array SeqNode) (U : List SeqNode) (h : U.length ≤ dst.size)
    (hd : dst.size < 2 ^ 32) : live (splice dst 0 U) U.length.toUInt32 = U.toArray := by
  have hn : U.length.toUInt32.toNat = U.length := by
    show (UInt32.ofNat _).toNat = _
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  apply Array.ext'
  show ((splice dst 0 U).extract 0 U.length.toUInt32.toNat).toList = U
  rw [hn, Array.toList_extract, List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero]
  exact splice_take dst U

/-! ## The union as a function of ids -/

/-- Every node of the union comes from one side, or is the merge of two
nodes sharing an id. -/
theorem seqUnion_mem (la lb : List SeqNode) (e : SeqNode) (he : e ∈ seqUnion la lb) :
    e ∈ la ∨ e ∈ lb ∨ ∃ x, x ∈ la ∧ ∃ y, y ∈ lb ∧ x.id_ = y.id_ ∧ e = seqJoin x y := by
  fun_induction seqUnion la lb with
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
    have hxe : x.id_ = y.id_ := UInt64.le_antisymm (UInt64.not_lt.mp hyx) (UInt64.not_lt.mp hxy)
    rcases List.mem_cons.mp he with h | h
    · exact Or.inr (Or.inr ⟨x, List.mem_cons_self, y, List.mem_cons_self, hxe, h⟩)
    · rcases ih h with h | h | ⟨u, hu, v, hv, huv⟩
      · exact Or.inl (List.mem_cons_of_mem x h)
      · exact Or.inr (Or.inl (List.mem_cons_of_mem y h))
      · exact Or.inr (Or.inr ⟨u, List.mem_cons_of_mem x hu, v, List.mem_cons_of_mem y hv, huv⟩)

/-- The id of a node of the union is an id of one side. -/
theorem seqUnion_id (la lb : List SeqNode) (e : SeqNode) (he : e ∈ seqUnion la lb) :
    (∃ x, x ∈ la ∧ x.id_ = e.id_) ∨ (∃ y, y ∈ lb ∧ y.id_ = e.id_) := by
  rcases seqUnion_mem la lb e he with h | h | ⟨x, hx, y, _, _, h⟩
  · exact Or.inl ⟨e, h, rfl⟩
  · exact Or.inr ⟨e, h, rfl⟩
  · exact Or.inl ⟨x, hx, by rw [h]; rfl⟩

theorem seqUnion_sorted (la lb : List SeqNode) (ha : la.Pairwise (fun x y => x.id_ < y.id_))
    (hb : lb.Pairwise (fun x y => x.id_ < y.id_)) :
    (seqUnion la lb).Pairwise (fun x y => x.id_ < y.id_) := by
  fun_induction seqUnion la lb with
  | case1 lb => exact hb
  | case2 x la => exact ha
  | case3 x la y lb hxy ih =>
    have ha' := List.pairwise_cons.mp ha
    have hb' := List.pairwise_cons.mp hb
    refine List.pairwise_cons.mpr ⟨?_, ih ha'.2 hb⟩
    intro z hz
    rcases seqUnion_id _ _ z hz with ⟨u, hu, huk⟩ | ⟨u, hu, huk⟩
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
    rcases seqUnion_id _ _ z hz with ⟨u, hu, huk⟩ | ⟨u, hu, huk⟩
    · rw [← huk]
      rcases List.mem_cons.mp hu with h | h
      · rw [h]; exact hyx
      · exact UInt64.lt_trans hyx (ha'.1 u h)
    · rw [← huk]; exact hb'.1 u hu
  | case5 x la y lb hxy hyx ih =>
    have hxe : x.id_ = y.id_ := UInt64.le_antisymm (UInt64.not_lt.mp hyx) (UInt64.not_lt.mp hxy)
    have ha' := List.pairwise_cons.mp ha
    have hb' := List.pairwise_cons.mp hb
    refine List.pairwise_cons.mpr ⟨?_, ih ha'.2 hb'.2⟩
    intro z hz
    show x.id_ < z.id_
    rcases seqUnion_id _ _ z hz with ⟨u, hu, huk⟩ | ⟨u, hu, huk⟩
    · rw [← huk]; exact ha'.1 u hu
    · rw [← huk, hxe]; exact hb'.1 u hu

/-- The node of a list with this id. -/
def seqOf : List SeqNode → UInt64 → Option SeqNode
  | [], _ => none
  | e :: l, k => if e.id_ = k then some e else seqOf l k

/-- The join of what two states hold under one id: the node of the side
that holds it, or `seq_join` of the two. -/
def joinOpt : Option SeqNode → Option SeqNode → Option SeqNode
  | none, y => y
  | some x, none => some x
  | some x, some y => some (seqJoin x y)

theorem seqOf_absent (l : List SeqNode) (k : UInt64) (h : ∀ e, e ∈ l → e.id_ ≠ k) :
    seqOf l k = none := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [seqOf, if_neg (h e List.mem_cons_self)]
    exact ih (fun e' he' => h e' (List.mem_cons_of_mem e he'))

theorem seqOf_some (l : List SeqNode) (k : UInt64) (n : SeqNode) (h : seqOf l k = some n) :
    n ∈ l ∧ n.id_ = k := by
  induction l with
  | nil => exact absurd h (by simp [seqOf])
  | cons x l ih =>
    by_cases hx : x.id_ = k
    · rw [seqOf, if_pos hx] at h
      rw [← Option.some.inj h]
      exact ⟨List.mem_cons_self, hx⟩
    · rw [seqOf, if_neg hx] at h
      exact ⟨List.mem_cons_of_mem x (ih h).1, (ih h).2⟩

theorem seqOf_mem (l : List SeqNode) (hs : l.Pairwise (fun x y => x.id_ < y.id_)) (e : SeqNode)
    (he : e ∈ l) : seqOf l e.id_ = some e := by
  induction l with
  | nil => cases he
  | cons x l ih =>
    have hx := List.pairwise_cons.mp hs
    rcases List.mem_cons.mp he with h | h
    · subst h; rw [seqOf, if_pos rfl]
    · have hne : x.id_ ≠ e.id_ := fun heq => UInt64.lt_irrefl _ (heq ▸ hx.1 e h)
      rw [seqOf, if_neg hne]
      exact ih hx.2 h

/-- **The union holds, under each id, the join of what the two sides hold
under it**: the node of the one side that holds the id, or `seq_join` of
the two nodes. -/
theorem seqUnion_refines (la lb : List SeqNode) (ha : la.Pairwise (fun x y => x.id_ < y.id_))
    (hb : lb.Pairwise (fun x y => x.id_ < y.id_)) (k : UInt64) :
    seqOf (seqUnion la lb) k = joinOpt (seqOf la k) (seqOf lb k) := by
  fun_induction seqUnion la lb with
  | case1 lb => rfl
  | case2 x la => cases seqOf (x :: la) k <;> rfl
  | case3 x la y lb hxy ih =>
    have ha' := List.pairwise_cons.mp ha
    have hb' := List.pairwise_cons.mp hb
    by_cases hk : x.id_ = k
    · have hz : seqOf (y :: lb) k = none := by
        apply seqOf_absent
        intro e he heq
        rcases List.mem_cons.mp he with h | h
        · rw [h] at heq; rw [hk, heq] at hxy; exact UInt64.lt_irrefl _ hxy
        · have := UInt64.lt_trans hxy (hb'.1 e h)
          rw [heq, hk] at this; exact UInt64.lt_irrefl _ this
      rw [hz]
      simp [seqOf, hk, joinOpt]
    · rw [seqOf, if_neg hk, ih ha'.2 hb]
      simp [seqOf, hk]
  | case4 x la y lb hxy hyx ih =>
    have ha' := List.pairwise_cons.mp ha
    have hb' := List.pairwise_cons.mp hb
    by_cases hk : y.id_ = k
    · have hz : seqOf (x :: la) k = none := by
        apply seqOf_absent
        intro e he heq
        rcases List.mem_cons.mp he with h | h
        · rw [h] at heq; rw [hk, heq] at hyx; exact UInt64.lt_irrefl _ hyx
        · have := UInt64.lt_trans hyx (ha'.1 e h)
          rw [heq, hk] at this; exact UInt64.lt_irrefl _ this
      rw [hz]
      simp [seqOf, hk, joinOpt]
    · rw [seqOf, if_neg hk, ih ha hb'.2]
      simp [seqOf, hk]
  | case5 x la y lb hxy hyx ih =>
    have hxe : x.id_ = y.id_ := UInt64.le_antisymm (UInt64.not_lt.mp hyx) (UInt64.not_lt.mp hxy)
    have ha' := List.pairwise_cons.mp ha
    have hb' := List.pairwise_cons.mp hb
    by_cases hk : x.id_ = k
    · have hk' : y.id_ = k := by rw [← hxe]; exact hk
      have hj : (seqJoin x y).id_ = k := hk
      rw [seqOf, if_pos hj, seqOf, if_pos hk, seqOf, if_pos hk']
      rfl
    · have hk' : ¬ y.id_ = k := by rw [← hxe]; exact hk
      have hj : ¬ (seqJoin x y).id_ = k := hk
      rw [seqOf, if_neg hj, ih ha'.2 hb'.2, seqOf, if_neg hk, seqOf, if_neg hk']

/-- Sorted lists that hold the same node under every id are equal. -/
theorem seqOf_inj (la lb : List SeqNode) (ha : la.Pairwise (fun x y => x.id_ < y.id_))
    (hb : lb.Pairwise (fun x y => x.id_ < y.id_)) (h : ∀ k, seqOf la k = seqOf lb k) : la = lb := by
  have half : ∀ (l₁ l₂ : List SeqNode), l₁.Pairwise (fun x y => x.id_ < y.id_) →
      (∀ k, seqOf l₁ k = seqOf l₂ k) → ∀ e, e ∈ l₁ → e ∈ l₂ := by
    intro l₁ l₂ h₁ heq e he
    have hv := seqOf_mem l₁ h₁ e he
    rw [heq] at hv
    exact (seqOf_some l₂ _ e hv).1
  exact Sorted.ext (fun x y : SeqNode => x.id_ < y.id_) (fun a => UInt64.lt_irrefl a.id_)
    (fun _ _ _ => UInt64.lt_trans) la lb ha hb
    (fun e => ⟨half la lb ha h e, half lb la hb (fun k => (h k).symm) e⟩)

theorem seqJoin_comm (x y : SeqNode) (h : x.id_ = y.id_) : seqJoin x y = seqJoin y x := by
  unfold seqJoin
  rw [h, maxJoin_comm x.parent, maxJoin_comm x.right, maxJoin_comm x.value, UInt64.or_comm]

theorem seqJoin_assoc (x y z : SeqNode) : seqJoin (seqJoin x y) z = seqJoin x (seqJoin y z) := by
  unfold seqJoin
  simp only [maxJoin_assoc, UInt64.or_assoc]

theorem seqJoin_idem (x : SeqNode) : seqJoin x x = x := by
  unfold seqJoin
  simp only [maxJoin_idem, UInt64.or_self]

/-- **The union is commutative** on sorted lists. -/
theorem seqUnion_comm (la lb : List SeqNode) (ha : la.Pairwise (fun x y => x.id_ < y.id_))
    (hb : lb.Pairwise (fun x y => x.id_ < y.id_)) : seqUnion la lb = seqUnion lb la := by
  apply seqOf_inj _ _ (seqUnion_sorted la lb ha hb) (seqUnion_sorted lb la hb ha)
  intro k
  rw [seqUnion_refines _ _ ha hb, seqUnion_refines _ _ hb ha]
  cases hx : seqOf la k with
  | none => cases seqOf lb k <;> rfl
  | some x =>
    cases hy : seqOf lb k with
    | none => rfl
    | some y =>
      show some (seqJoin x y) = some (seqJoin y x)
      rw [seqJoin_comm x y (by rw [(seqOf_some la k x hx).2, (seqOf_some lb k y hy).2])]

/-- **The union is associative** on sorted lists. -/
theorem seqUnion_assoc (la lb lc : List SeqNode) (ha : la.Pairwise (fun x y => x.id_ < y.id_))
    (hb : lb.Pairwise (fun x y => x.id_ < y.id_)) (hc : lc.Pairwise (fun x y => x.id_ < y.id_)) :
    seqUnion (seqUnion la lb) lc = seqUnion la (seqUnion lb lc) := by
  have hab := seqUnion_sorted la lb ha hb
  have hbc := seqUnion_sorted lb lc hb hc
  apply seqOf_inj _ _ (seqUnion_sorted _ _ hab hc) (seqUnion_sorted _ _ ha hbc)
  intro k
  rw [seqUnion_refines _ _ hab hc, seqUnion_refines _ _ ha hb, seqUnion_refines _ _ ha hbc,
    seqUnion_refines _ _ hb hc]
  cases seqOf la k <;> cases seqOf lb k <;> cases seqOf lc k <;> try rfl
  show some (seqJoin (seqJoin _ _) _) = some (seqJoin _ (seqJoin _ _))
  rw [seqJoin_assoc]

/-- **The union is idempotent** on a sorted list. -/
theorem seqUnion_idem (la : List SeqNode) (ha : la.Pairwise (fun x y => x.id_ < y.id_)) :
    seqUnion la la = la := by
  apply seqOf_inj _ _ (seqUnion_sorted la la ha ha) ha
  intro k
  rw [seqUnion_refines _ _ ha ha]
  cases seqOf la k with
  | none => rfl
  | some x => show some (seqJoin x x) = some x; rw [seqJoin_idem]

/-! ## Agreement, and the union of two valid states -/

/-- **Records of one id agree up to the deleted bit**: what two correct
replicas hold under one id differs at most in that bit, because every
other field of a node is fixed at its creation. `seq_valid` on each state
alone cannot check it. -/
def Agree (la lb : List SeqNode) : Prop :=
  ∀ x, x ∈ la → ∀ y, y ∈ lb → x.id_ = y.id_ →
    x.parent = y.parent ∧ x.right = y.right ∧ x.value = y.value ∧
      x.flags ||| SEQ_DELETED = y.flags ||| SEQ_DELETED

/-- The join of two agreeing records is the first with the deleted bits
OR-ed. -/
theorem seqJoin_agree (x y : SeqNode) (hp : x.parent = y.parent) (hr : x.right = y.right)
    (hval : x.value = y.value) (hf : x.flags ||| SEQ_DELETED = y.flags ||| SEQ_DELETED) :
    seqJoin x y = if isDeleted y = true then mark x else x := by
  have hflags : x.flags ||| y.flags =
      if isDeleted y = true then x.flags ||| SEQ_DELETED else x.flags := by
    unfold isDeleted
    unfold SEQ_DELETED at hf ⊢
    by_cases hd : y.flags &&& 2 = 0
    · rw [if_neg (by rw [hd]; decide)]
      bv_decide (config := { timeout := 120 })
    · rw [if_pos (by rw [bne_iff_ne]; exact hd)]
      bv_decide (config := { timeout := 120 })
  unfold seqJoin
  rw [← hp, ← hr, ← hval, maxJoin_idem, maxJoin_idem, maxJoin_idem, hflags]
  unfold mark
  split <;> rfl

/-- The state invariant on the list of the nodes. -/
structure ListValid (l : List SeqNode) (vv : Array UInt64) : Prop where
  sorted : l.Pairwise (fun x y => x.id_ < y.id_)
  node : ∀ n, n ∈ l → NodeOk n
  observed : ∀ n, n ∈ l → (dotActor n.id_).toNat < vv.size ∧
    dotSeq n.id_ ≤ vv.getD (dotActor n.id_).toNat 0
  parent : ∀ n, n ∈ l → n.parent = 0 ∨ ∃ m, m ∈ l ∧ m.id_ = n.parent
  right : ∀ n, n ∈ l → n.right = 0 ∨ ∃ m, m ∈ l ∧ m.id_ = n.right

theorem holds_iff (nodes : Array SeqNode) (id : UInt64) :
    Holds nodes id ↔ ∃ m, m ∈ nodes.toList ∧ m.id_ = id := by
  constructor
  · rintro ⟨j, hj, h⟩
    exact ⟨nodes.getD j default, (mem_toList nodes _).mpr ⟨j, hj, rfl⟩, h⟩
  · rintro ⟨m, hm, h⟩
    obtain ⟨j, hj, rfl⟩ := (mem_toList nodes m).mp hm
    exact ⟨j, hj, h⟩

theorem sorted_toList {nodes : Array SeqNode} (hs : IdSorted nodes) :
    nodes.toList.Pairwise (fun x y => x.id_ < y.id_) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  rw [Array.length_toList] at hi hj
  have h1 := toList_getD nodes i hi
  have h2 := toList_getD nodes j hj
  rw [List.getElem?_eq_getElem (by rw [Array.length_toList]; exact hi)] at h1
  rw [List.getElem?_eq_getElem (by rw [Array.length_toList]; exact hj)] at h2
  rw [Option.some.inj h1, Option.some.inj h2]
  exact hs.lt i j hij hj

theorem SeqValid.toList {nodes : Array SeqNode} {vv : Array UInt64} (h : SeqValid nodes vv) :
    ListValid nodes.toList vv where
  sorted := sorted_toList h.sorted
  node := by
    intro n hn
    obtain ⟨j, hj, rfl⟩ := (mem_toList nodes n).mp hn
    exact h.node j hj
  observed := by
    intro n hn
    obtain ⟨j, hj, rfl⟩ := (mem_toList nodes n).mp hn
    exact h.observed j hj
  parent := by
    intro n hn
    obtain ⟨j, hj, rfl⟩ := (mem_toList nodes n).mp hn
    exact (h.parent j hj).imp (fun x => x) (holds_iff nodes _).mp
  right := by
    intro n hn
    obtain ⟨j, hj, rfl⟩ := (mem_toList nodes n).mp hn
    exact (h.right j hj).imp (fun x => x) (holds_iff nodes _).mp

theorem seqValid_of_list (l : List SeqNode) (vv : Array UInt64) (h : ListValid l vv)
    (hvv : vv.size ≤ 65536) (hseqs : ∀ p, p < vv.size → vv.getD p 0 ≤ DOT_SEQ_MAX)
    (hlen : l.length ≤ 2147483647) : SeqValid l.toArray vv := by
  have hmem : ∀ p, p < l.toArray.size → l.toArray.getD p default ∈ l := by
    intro p hp
    have := (mem_toList l.toArray (l.toArray.getD p default)).mpr ⟨p, hp, rfl⟩
    simpa using this
  have hholds : ∀ id, (∃ m, m ∈ l ∧ m.id_ = id) → Holds l.toArray id := by
    intro id hm
    apply (holds_iff l.toArray id).mpr
    simpa using hm
  refine ⟨hvv, by simpa using hlen, hseqs, ?_, fun p hp => h.node _ (hmem p hp),
    fun p hp => h.observed _ (hmem p hp), fun p hp => (h.parent _ (hmem p hp)).imp (fun x => x)
      (hholds _), fun p hp => (h.right _ (hmem p hp)).imp (fun x => x) (hholds _)⟩
  intro p hp1 hp
  have hsz : l.toArray.size = l.length := by simp
  have hp' : p < l.length := by omega
  have key := List.pairwise_iff_getElem.mp h.sorted (p - 1) p (by omega) hp' (by omega)
  have e1 : idAt l.toArray (p - 1) = (l[p - 1]'(by omega)).id_ := by
    unfold idAt; rw [getD_getElem _ _ _ (by omega)]; simp
  have e2 : idAt l.toArray p = (l[p]'hp').id_ := by
    unfold idAt; rw [getD_getElem _ _ _ hp]; simp
  rw [e1, e2]
  exact key

/-- What the union holds of each side under agreement: under the id of a
node of either side, a node with that parent and right origin; and every
node of the union is a node of one side, possibly with the deleted bit
set. -/
theorem union_keeps (la lb : List SeqNode) (ha : la.Pairwise (fun x y => x.id_ < y.id_))
    (hb : lb.Pairwise (fun x y => x.id_ < y.id_)) (hag : Agree la lb) :
    (∀ x, x ∈ la → ∃ n, n ∈ seqUnion la lb ∧ n.id_ = x.id_ ∧ n.parent = x.parent ∧
      n.right = x.right) ∧
    (∀ y, y ∈ lb → ∃ n, n ∈ seqUnion la lb ∧ n.id_ = y.id_ ∧ n.parent = y.parent ∧
      n.right = y.right) ∧
    (∀ n, n ∈ seqUnion la lb → ∃ x, (x ∈ la ∨ x ∈ lb) ∧ (n = x ∨ n = mark x)) := by
  have hjoin : ∀ x, x ∈ la → ∀ y, y ∈ lb → x.id_ = y.id_ →
      (seqJoin x y = x ∨ seqJoin x y = mark x) := by
    intro x hx y hy hid
    obtain ⟨h1, h2, h3, h4⟩ := hag x hx y hy hid
    rw [seqJoin_agree x y h1 h2 h3 h4]
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have hu := seqUnion_refines la lb ha hb x.id_
    rw [seqOf_mem la ha x hx] at hu
    cases hy : seqOf lb x.id_ with
    | none =>
      rw [hy] at hu
      exact ⟨x, (seqOf_some _ _ _ hu).1, rfl, rfl, rfl⟩
    | some y =>
      rw [hy] at hu
      have hy' := seqOf_some lb _ y hy
      refine ⟨seqJoin x y, (seqOf_some _ _ _ hu).1, rfl, ?_, ?_⟩
      · rcases hjoin x hx y hy'.1 hy'.2.symm with h | h <;> rw [h] <;> rfl
      · rcases hjoin x hx y hy'.1 hy'.2.symm with h | h <;> rw [h] <;> rfl
  · intro y hy
    have hu := seqUnion_refines la lb ha hb y.id_
    rw [seqOf_mem lb hb y hy] at hu
    cases hx : seqOf la y.id_ with
    | none =>
      rw [hx] at hu
      exact ⟨y, (seqOf_some _ _ _ hu).1, rfl, rfl, rfl⟩
    | some x =>
      rw [hx] at hu
      have hx' := seqOf_some la _ x hx
      obtain ⟨h1, h2, _, _⟩ := hag x hx'.1 y hy hx'.2
      refine ⟨seqJoin x y, (seqOf_some _ _ _ hu).1, hx'.2, ?_, ?_⟩
      · rcases hjoin x hx'.1 y hy hx'.2 with h | h <;> rw [h, ← h1] <;> rfl
      · rcases hjoin x hx'.1 y hy hx'.2 with h | h <;> rw [h, ← h2] <;> rfl
  · intro n hn
    rcases seqUnion_mem la lb n hn with h | h | ⟨x, hx, y, hy, hid, h⟩
    · exact ⟨n, Or.inl h, Or.inl rfl⟩
    · exact ⟨n, Or.inr h, Or.inl rfl⟩
    · exact ⟨x, Or.inl hx, by rw [h]; exact hjoin x hx y hy hid⟩

/-- **The union of two valid states that agree is valid** for the
pointwise maximum of the vectors. -/
theorem seqUnion_valid (la lb : List SeqNode) (avv bvv : Array UInt64) (ha : ListValid la avv)
    (hb : ListValid lb bvv) (hsz : avv.size = bvv.size) (hag : Agree la lb) :
    ListValid (seqUnion la lb) (vvJoin avv bvv) := by
  obtain ⟨keepA, keepB, from_⟩ := union_keeps la lb ha.sorted hb.sorted hag
  have hheld : ∀ x, (x ∈ la ∨ x ∈ lb) → ∀ id, (id = 0 ∨ ∃ m, (m ∈ la ∨ m ∈ lb) ∧ m.id_ = id) →
      id = 0 ∨ ∃ m, m ∈ seqUnion la lb ∧ m.id_ = id := by
    intro x _ id h
    rcases h with h | ⟨m, hm, hid⟩
    · exact Or.inl h
    · rcases hm with hm | hm
      · obtain ⟨n, hn, hnid, _, _⟩ := keepA m hm
        exact Or.inr ⟨n, hn, by rw [hnid, hid]⟩
      · obtain ⟨n, hn, hnid, _, _⟩ := keepB m hm
        exact Or.inr ⟨n, hn, by rw [hnid, hid]⟩
  refine ⟨seqUnion_sorted la lb ha.sorted hb.sorted, ?_, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨x, hx, hnx⟩ := from_ n hn
    have hok : NodeOk x := hx.elim (ha.node x) (hb.node x)
    rcases hnx with rfl | rfl
    · exact hok
    · exact nodeOk_mark x hok
  · intro n hn
    obtain ⟨x, hx, hnx⟩ := from_ n hn
    have hid : n.id_ = x.id_ := by rcases hnx with rfl | rfl <;> rfl
    rw [hid, vvJoin_size]
    rcases hx with hx | hx
    · have := ha.observed x hx
      refine ⟨this.1, ?_⟩
      rw [vvJoin_getD avv bvv _ this.1]
      exact UInt64.le_trans this.2 (maxJoin_left _ _)
    · have := hb.observed x hx
      refine ⟨by rw [hsz]; exact this.1, ?_⟩
      rw [vvJoin_getD avv bvv _ (by rw [hsz]; exact this.1)]
      exact UInt64.le_trans this.2 (maxJoin_right _ _)
  · intro n hn
    obtain ⟨x, hx, hnx⟩ := from_ n hn
    have hp : n.parent = x.parent := by rcases hnx with rfl | rfl <;> rfl
    rw [hp]
    apply hheld x hx
    rcases hx with hx | hx
    · exact (ha.parent x hx).imp (fun h => h) (fun ⟨m, hm, h⟩ => ⟨m, Or.inl hm, h⟩)
    · exact (hb.parent x hx).imp (fun h => h) (fun ⟨m, hm, h⟩ => ⟨m, Or.inr hm, h⟩)
  · intro n hn
    obtain ⟨x, hx, hnx⟩ := from_ n hn
    have hp : n.right = x.right := by rcases hnx with rfl | rfl <;> rfl
    rw [hp]
    apply hheld x hx
    rcases hx with hx | hx
    · exact (ha.right x hx).imp (fun h => h) (fun ⟨m, hm, h⟩ => ⟨m, Or.inl hm, h⟩)
    · exact (hb.right x hx).imp (fun h => h) (fun ⟨m, hm, h⟩ => ⟨m, Or.inr hm, h⟩)

/-! ## Tree shape of the union -/

/-- A chain of parents in one array is a chain in another that holds, under
each id of the first, a node with the same parent. -/
theorem chain_lift (A U : Array SeqNode)
    (h : ∀ j, j < A.size → ∃ j', j' < U.size ∧ idAt U j' = idAt A j ∧
      (U.getD j' default).parent = (A.getD j default).parent) :
    ∀ L, UpChain A L → UpChain U L := by
  intro L
  induction L with
  | nil => intro _; trivial
  | cons a rest ih =>
    intro hL
    obtain ⟨j, hj, hid, hpar, hrest⟩ := hL
    obtain ⟨j', hj', hid', hpar'⟩ := h j hj
    exact ⟨j', hj', by rw [hid', hid], by rw [hpar', hpar], ih hrest⟩

/-- **The union of two trees that agree is a tree.** -/
theorem rooted_union (a b : Array SeqNode) (ha : IdSorted a) (hb : IdSorted b)
    (hag : Agree a.toList b.toList) (hra : Rooted a) (hrb : Rooted b) :
    Rooted (seqUnion a.toList b.toList).toArray := by
  obtain ⟨keepA, keepB, from_⟩ :=
    union_keeps a.toList b.toList (sorted_toList ha) (sorted_toList hb) hag
  have hidx : ∀ n, n ∈ seqUnion a.toList b.toList → ∃ j',
      j' < (seqUnion a.toList b.toList).toArray.size ∧
      (seqUnion a.toList b.toList).toArray.getD j' default = n := by
    intro n hn
    exact (mem_toList _ n).mp (by simpa using hn)
  have lift : ∀ (A : Array SeqNode), (∀ x, x ∈ A.toList → ∃ n, n ∈ seqUnion a.toList b.toList ∧
        n.id_ = x.id_ ∧ n.parent = x.parent ∧ n.right = x.right) →
      ∀ L, UpChain A L → UpChain (seqUnion a.toList b.toList).toArray L := by
    intro A hA
    apply chain_lift
    intro j hj
    obtain ⟨n, hn, hid, hpar, _⟩ := hA _ ((mem_toList A _).mpr ⟨j, hj, rfl⟩)
    obtain ⟨j', hj', hget⟩ := hidx n hn
    exact ⟨j', hj', by unfold idAt; rw [hget, hid], by rw [hget, hpar]⟩
  intro j hj
  have hmem : (seqUnion a.toList b.toList).toArray.getD j default ∈ seqUnion a.toList b.toList := by
    have := (mem_toList (seqUnion a.toList b.toList).toArray _).mpr ⟨j, hj, rfl⟩
    simpa using this
  obtain ⟨x, hx, hnx⟩ := from_ _ hmem
  have hid : idAt (seqUnion a.toList b.toList).toArray j = x.id_ := by
    unfold idAt
    rcases hnx with h | h <;> rw [h] <;> rfl
  rw [hid]
  rcases hx with hx | hx
  · obtain ⟨i, hi, rfl⟩ := (mem_toList a x).mp hx
    obtain ⟨P, hP⟩ := hra i hi
    exact ⟨P, lift a keepA _ hP⟩
  · obtain ⟨i, hi, rfl⟩ := (mem_toList b x).mp hx
    obtain ⟨P, hP⟩ := hrb i hi
    exact ⟨P, lift b keepB _ hP⟩

/-! ## `seq_merge` on valid states -/

/-- **`seq_merge` of two valid states that agree.** When the union fits
the destination and has at most `SEQ_SLOT` nodes, the merge answers `Ok`
with its length; the live nodes of the destination are the union
(`seqUnion`: under each id the node of the side that holds it, or the
first side's node with the deleted bits OR-ed, `seqUnion_refines` and
`seqJoin_agree`); the vector is the pointwise maximum; the state
satisfies `SeqValid`; and it is a tree when both sources are. -/
theorem seq_merge_valid (dst a b : Array SeqNode) (dvv avv bvv : Array UInt64)
    (hd : dst.size < 2 ^ 32) (ha : a.size < 2 ^ 32) (hb : b.size < 2 ^ 32)
    (hdv : dvv.size < 2 ^ 32) (hav : avv.size = dvv.size) (hbv : bvv.size = dvv.size)
    (hva : SeqValid a avv) (hvb : SeqValid b bvv) (hag : Agree a.toList b.toList)
    (hfit : (seqUnion a.toList b.toList).length ≤ dst.size)
    (hslots : (seqUnion a.toList b.toList).length ≤ 2147483647)
    (fuel : Nat) (hf : a.size + b.size < fuel) (hfv : dvv.size < fuel) :
    ∃ (k : UInt32) (dst' : Array SeqNode),
      seq_merge dst dvv a avv b bvv fuel = some (.Ok k, dst', vvJoin avv bvv) ∧
      k.toNat = (seqUnion a.toList b.toList).length ∧
      live dst' k = (seqUnion a.toList b.toList).toArray ∧
      SeqValid (live dst' k) (vvJoin avv bvv) ∧
      (Rooted a → Rooted b → Rooted (live dst' k)) := by
  have hspec := seq_merge_spec dst a b dvv avv bvv hd ha hb hdv hav hbv fuel hf hfv
  rw [if_pos hfit] at hspec
  have hlive := live_splice dst (seqUnion a.toList b.toList) hfit hd
  have hk : (seqUnion a.toList b.toList).length.toUInt32.toNat =
      (seqUnion a.toList b.toList).length := by
    show (UInt32.ofNat _).toNat = _
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  refine ⟨_, _, hspec, hk, hlive, ?_, ?_⟩
  · rw [hlive]
    apply seqValid_of_list _ _
      (seqUnion_valid _ _ avv bvv hva.toList hvb.toList (by rw [hav, hbv]) hag)
      (by rw [vvJoin_size]; exact hva.actors) ?_ hslots
    intro p hp
    rw [vvJoin_size] at hp
    rw [vvJoin_getD avv bvv p hp]
    exact maxJoin_le _ _ _ (hva.seqs p hp) (hvb.seqs p (by rw [hbv, ← hav]; exact hp))
  · intro hra hrb
    rw [hlive]
    exact rooted_union a b hva.sorted hvb.sorted hag hra hrb

/-- **`seq_merge` followed by `seq_index`**: the merge of two valid trees
that agree, then `seq_index` on the live nodes, leaves a state that
satisfies every invariant (`SeqValid`, `Indexed`, `Depths`), and
`seq_index` answers the length of the document of the union. -/
theorem seq_merge_index (dst a b : Array SeqNode) (dvv avv bvv : Array UInt64)
    (hd : dst.size < 2 ^ 32) (ha : a.size < 2 ^ 32) (hb : b.size < 2 ^ 32)
    (hdv : dvv.size < 2 ^ 32) (hav : avv.size = dvv.size) (hbv : bvv.size = dvv.size)
    (hva : SeqValid a avv) (hvb : SeqValid b bvv) (hag : Agree a.toList b.toList)
    (hra : Rooted a) (hrb : Rooted b)
    (hfit : (seqUnion a.toList b.toList).length ≤ dst.size)
    (hslots : (seqUnion a.toList b.toList).length ≤ 2147483647)
    (fuel : Nat) (hf : a.size + b.size < fuel) (hfv : dvv.size < fuel)
    (index scratch : Array UInt32) (hi : index.size < 2 ^ 32) (hs : scratch.size < 2 ^ 32)
    (h2 : 2 ≤ index.size) (hcap : (seqUnion a.toList b.toList).length ≤ cap index)
    (hscr : 6 * (seqUnion a.toList b.toList).length + 2 ≤ scratch.size)
    (hfi : 3 * (seqUnion a.toList b.toList).length + 3 ≤ fuel) :
    ∃ (k v : UInt32) (dst' : Array SeqNode) (index' scratch' : Array UInt32),
      seq_merge dst dvv a avv b bvv fuel = some (.Ok k, dst', vvJoin avv bvv) ∧
      live dst' k = (seqUnion a.toList b.toList).toArray ∧
      seq_index (live dst' k) index scratch fuel = some (.Ok v, index', scratch') ∧
      v.toNat = (doc (seqUnion a.toList b.toList).toArray).length ∧
      SeqValid (live dst' k) (vvJoin avv bvv) ∧ Indexed (live dst' k) index' ∧
      Depths (live dst' k) index' := by
  obtain ⟨k, dst', hm, hk, hlive, hvalid, hroot⟩ := seq_merge_valid dst a b dvv avv bvv hd ha hb hdv
    hav hbv hva hvb hag hfit hslots fuel hf hfv
  have hsz : (live dst' k).size = (seqUnion a.toList b.toList).length := by rw [hlive]; simp
  obtain ⟨v, index', scratch', hix, hv, _, _, hx, hdp⟩ := seq_index_tree hvalid (hroot hra hrb)
    index scratch hi hs h2 (by rw [hsz]; exact hcap) (by rw [hsz]; exact hscr) fuel
    (by rw [hsz]; exact hfi)
  exact ⟨k, v, dst', index', scratch', hm, hlive, hix, by rw [hv, hlive], hvalid, hx, hdp⟩

/-- **`seq_merge` does not bound the node count**: a union of more than
`SEQ_SLOT` (`2^31 - 1`) nodes that fits the destination is stored and
answered with `Ok`, and the result is not a valid state for any vector,
because `seq_valid` requires at most `SEQ_SLOT` nodes. (Such a union needs
sources of `2^30` nodes; no instance is constructed here.) -/
theorem seq_merge_oversize (dst a b : Array SeqNode) (dvv avv bvv : Array UInt64)
    (hd : dst.size < 2 ^ 32) (ha : a.size < 2 ^ 32) (hb : b.size < 2 ^ 32)
    (hdv : dvv.size < 2 ^ 32) (hav : avv.size = dvv.size) (hbv : bvv.size = dvv.size)
    (hfit : (seqUnion a.toList b.toList).length ≤ dst.size)
    (hbig : 2147483647 < (seqUnion a.toList b.toList).length)
    (fuel : Nat) (hf : a.size + b.size < fuel) (hfv : dvv.size < fuel) :
    ∃ (k : UInt32) (dst' : Array SeqNode),
      seq_merge dst dvv a avv b bvv fuel = some (.Ok k, dst', vvJoin avv bvv) ∧
      ∀ vv, ¬ SeqValid (live dst' k) vv := by
  have hspec := seq_merge_spec dst a b dvv avv bvv hd ha hb hdv hav hbv fuel hf hfv
  rw [if_pos hfit] at hspec
  refine ⟨_, _, hspec, fun vv hv => ?_⟩
  have hs := hv.slots
  rw [live_splice dst (seqUnion a.toList b.toList) hfit hd] at hs
  simp at hs
  omega

/-- **Merging in either order gives the same state**: for sorted sources
and destinations the union fits, `seq_merge(a, b)` and `seq_merge(b, a)`
answer the same count and leave the same live nodes and the same vector,
so the same document. -/
theorem seq_merge_comm (d₁ d₂ a b : Array SeqNode) (v₁ v₂ avv bvv : Array UInt64)
    (hd₁ : d₁.size < 2 ^ 32) (hd₂ : d₂.size < 2 ^ 32) (ha : a.size < 2 ^ 32) (hb : b.size < 2 ^ 32)
    (hv₁ : v₁.size < 2 ^ 32) (hv₂ : v₂.size = v₁.size) (hav : avv.size = v₁.size)
    (hbv : bvv.size = v₁.size) (hsa : IdSorted a) (hsb : IdSorted b)
    (hfit₁ : (seqUnion a.toList b.toList).length ≤ d₁.size)
    (hfit₂ : (seqUnion a.toList b.toList).length ≤ d₂.size)
    (fuel : Nat) (hf : a.size + b.size < fuel) (hfv : v₁.size < fuel) :
    ∃ (k : UInt32) (x y : Array SeqNode) (vv : Array UInt64),
      seq_merge d₁ v₁ a avv b bvv fuel = some (.Ok k, x, vv) ∧
      seq_merge d₂ v₂ b bvv a avv fuel = some (.Ok k, y, vv) ∧
      live x k = live y k ∧ doc (live x k) = doc (live y k) := by
  have hcomm := seqUnion_comm a.toList b.toList (sorted_toList hsa) (sorted_toList hsb)
  have h1 := seq_merge_spec d₁ a b v₁ avv bvv hd₁ ha hb hv₁ hav hbv fuel hf hfv
  have h2 := seq_merge_spec d₂ b a v₂ bvv avv hd₂ hb ha (by omega) (by omega) (by omega) fuel
    (by omega) (by omega)
  rw [if_pos hfit₁] at h1
  rw [← hcomm, if_pos hfit₂, vvJoin_comm bvv avv (by omega)] at h2
  have hl : live (splice d₁ 0 (seqUnion a.toList b.toList))
        (seqUnion a.toList b.toList).length.toUInt32 =
      live (splice d₂ 0 (seqUnion a.toList b.toList))
        (seqUnion a.toList b.toList).length.toUInt32 := by
    rw [live_splice d₁ _ hfit₁ hd₁, live_splice d₂ _ hfit₂ hd₂]
  exact ⟨_, _, _, _, h1, h2, hl, by rw [hl]⟩

/-- **Merging a state with itself changes nothing**: the live nodes of the
destination are the source's and the vector is the source's. -/
theorem seq_merge_idem (dst a : Array SeqNode) (dvv avv : Array UInt64) (hd : dst.size < 2 ^ 32)
    (hdv : dvv.size < 2 ^ 32) (hav : avv.size = dvv.size) (hsa : IdSorted a)
    (hfit : a.size ≤ dst.size) (fuel : Nat) (hf : a.size + a.size < fuel) (hfv : dvv.size < fuel) :
    ∃ (k : UInt32) (dst' : Array SeqNode),
      seq_merge dst dvv a avv a avv fuel = some (.Ok k, dst', avv) ∧ k.toNat = a.size ∧
      live dst' k = a := by
  have hidem := seqUnion_idem a.toList (sorted_toList hsa)
  have h1 := seq_merge_spec dst a a dvv avv avv hd (by omega) (by omega) hdv hav hav fuel hf hfv
  rw [hidem, Array.length_toList, if_pos hfit, vvJoin_idem] at h1
  have hl := live_splice dst a.toList (by rw [Array.length_toList]; exact hfit) hd
  rw [Array.length_toList] at hl
  exact ⟨_, _, h1, size_toUInt32 a (by omega), by rw [hl]⟩

/-! ## A stale index after a real merge -/

/-- **A real `seq_merge` leaves a stale index with an unchanged count**
(kernel-checked). One replica holds the node visible and has built its
index; the other holds it deleted. `seq_merge` of the two answers `Ok(1)`,
the count the index records, and the destination holds the node deleted,
so the document is empty; the old index still passes the header test of
the reads: `seq_len` answers 1 and `seq_read` writes the deleted value.
So such a merge exists, and the rule "rebuild the index after every
`seq_merge`" cannot be replaced by a comparison of counts. -/
theorem seq_merge_stale_index :
    (seq_index #[{ id_ := 1, parent := 0, right := 0, value := 7, flags := 1 }]
        (Array.replicate 6 0) (Array.replicate 8 0) 40).map (·.2.1) = some #[1, 1, 0, 1, 0, 1] ∧
    seq_merge #[default] #[0]
        #[{ id_ := 1, parent := 0, right := 0, value := 7, flags := 1 }] #[1]
        #[{ id_ := 1, parent := 0, right := 0, value := 7, flags := 3 }] #[1] 40 =
      some (.Ok 1, #[{ id_ := 1, parent := 0, right := 0, value := 7, flags := 3 }], #[1]) ∧
    doc #[{ id_ := 1, parent := 0, right := 0, value := 7, flags := 3 }] = [] ∧
    seq_len #[{ id_ := 1, parent := 0, right := 0, value := 7, flags := 3 }] #[1, 1, 0, 1, 0, 1] 8 =
      some (.Ok 1) ∧
    seq_read #[{ id_ := 1, parent := 0, right := 0, value := 7, flags := 3 }] #[1, 1, 0, 1, 0, 1]
        #[0] 8 = some (.Ok 1, #[7]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end Oak.Stdlib.Crdt.SeqRefinement
