import Oak.BoundedLawsExtracted
import Oak.BoundedProduct
import Oak.BoundedLattice

/-! Interpret an eight-bit DNF as the set of its three-bit clauses. A valuation
models the DNF when one present clause is a subset of the valuation. A product
clause is the union of a present clause from each operand. These interpretations
permit algebraic proofs for all DNF words without enumerating triples of words. -/

namespace Oak.BoundedScalarLaws
open BoundedLawsExtracted

theorem mergeSome (p : Prop) [Decidable p] (x y : α) :
    (if p then some x else some y) = some (if p then x else y) := by
  split <;> rfl

/-- Denotation at a valuation, read from the eight source loop iterations. -/
def holds (d v : UInt8) : Bool := (BoundedLawsExtracted.dnf_holds d v 9).getD false

theorem holdsRun (d v : UInt8) (fuel : Nat) :
    BoundedLawsExtracted.dnf_holds d v (fuel + 9) = some (holds d v) := by
  simp [holds, dnf_holds, dnf_holds.loop1, dnf_has, clause_holds,
    mergeSome, bind, pure, Option.bind]

/-- Word of all unions of a left and a right clause. -/
def product (a b : UInt8) : UInt8 := Oak.BoundedProduct.mergedRows a b 0 0 8

theorem productRun (a b : UInt8) (fuel : Nat) :
    BoundedLawsExtracted.dnf_product a b (fuel + 9) = some (product a b) := by
  exact Oak.BoundedProduct.product_exact a b fuel

abbrev Mask := BitVec 3
def masks : List Mask := [0, 1, 2, 3, 4, 5, 6, 7]
def low (v : UInt8) : Mask := BitVec.ofNat 3 v.toNat
def fits (c v : Mask) : Prop := c ||| v = v
def bit (d : UInt8) (c : Mask) : Bool := d.toBitVec.getLsbD c.toNat
def has (d : UInt8) (c : Mask) : Prop := bit d c = true
def models (d : UInt8) (v : Mask) : Prop := ∃ c, has d c ∧ fits c v
def entails (a b : UInt8) : Prop := ∀ v, models a v → models b v
def cover (d : UInt8) : UInt8 := (dnf_covered d 0).getD 0
def accepts (a b : UInt8) : Bool := (a &&& ~~~(cover b)) == 0
def witness (a b : UInt8) : UInt8 := (dnf_countermodel a b 0).getD 0


theorem mask_mem (c : Mask) : c ∈ masks := by revert c; decide +kernel

def contains (d : UInt8) (c : UInt32) : Bool := ((d.toUInt32 >>> c) &&& 1) == 1

set_option maxRecDepth 8192 in
theorem source_bit : ∀ (d : BitVec 8) (c : Mask),
    contains ⟨d⟩ c.toNat.toUInt32 = bit ⟨d⟩ c := by decide +kernel

set_option maxRecDepth 8192 in
private theorem source_clause : ∀ (v : BitVec 8) (c : Mask),
    ((c.toNat.toUInt8 &&& ~~~(UInt8.ofBitVec v)) == 0) = decide (c ||| low ⟨v⟩ = low ⟨v⟩) := by
  decide +kernel

theorem holds_spec (d v : UInt8) : holds d v = true ↔ models d (low v) := by
  have asList : holds d v = masks.any (fun c =>
      contains d c.toNat.toUInt32 && ((c.toNat.toUInt8 &&& ~~~v) == 0)) := by
    simp [holds, dnf_holds, dnf_holds.loop1, dnf_has, clause_holds, mergeSome, bind, pure,
      Option.bind, masks, contains, Bool.or_assoc]
  rw [asList, List.any_eq_true]
  simp [mask_mem, source_bit d.toBitVec, source_clause v.toBitVec, models, has, fits]

private theorem or_bit (a b : UInt8) (k : Mask) :
    bit (a ||| b) k = (bit a k || bit b k) := by
  simp [bit, UInt8.toBitVec_or, BitVec.getLsbD_or]

theorem zero_bit (k : Mask) : bit 0 k = false := BitVec.getLsbD_zero

theorem word_ext {a b : UInt8} (h : ∀ k, bit a k = bit b k) : a = b := by
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  exact h (BitVec.ofNatLT i hi)

theorem subset_word (a b : UInt8) :
    a &&& ~~~b = 0 ↔ ∀ i, has a i → has b i := by
  constructor
  · intro h k hk
    have e := congrArg (fun w : UInt8 => bit w k) h
    have bound : k.toNat < 8 := k.isLt
    simp [bit, UInt8.toBitVec_and, UInt8.toBitVec_not, bound] at e
    simpa [has, bit, bound] using e hk
  · intro h
    apply word_ext
    intro k
    have bound : k.toNat < 8 := k.isLt
    have hk := h k
    simp [bit, UInt8.toBitVec_and, UInt8.toBitVec_not, bound, has] at hk ⊢
    exact hk

set_option maxRecDepth 8192 in
set_option maxHeartbeats 32000000 in
theorem cover_table : ∀ (d : BitVec 8) (k : Mask),
    has (cover ⟨d⟩) k ↔ ∃ c, has ⟨d⟩ c ∧ c ||| k = k := by
  unfold has
  decide +kernel

theorem fits_refl (k : Mask) : fits k k := by simp [fits]
theorem fits_trans : ∀ a b c : Mask, fits a b → fits b c → fits a c := by
  unfold fits; decide +kernel
theorem fits_or : ∀ a b c : Mask, fits (a ||| b) c ↔ fits a c ∧ fits b c := by
  unfold fits; decide +kernel

theorem accepts_spec (a b : UInt8) : accepts a b = true ↔ entails a b := by
  simp only [accepts, beq_iff_eq, subset_word]
  constructor
  · rintro h v ⟨c, hc, hcv⟩
    obtain ⟨j, hj, hjc⟩ := (cover_table b.toBitVec c).mp (h c hc)
    exact ⟨j, hj, fits_trans _ _ _ hjc hcv⟩
  · intro h c hc
    exact (cover_table b.toBitVec c).mpr (h c ⟨c, hc, fits_refl c⟩)

theorem decideRun (a b : UInt8) (fuel : Nat) :
    dnf_decide a b fuel = some (accepts a b) := rfl
theorem witnessRun (a b : UInt8) (fuel : Nat) :
    dnf_countermodel a b fuel = some (witness a b) := rfl

theorem low_val (k : Mask) : low k.toNat.toUInt8 = k := by revert k; decide +kernel

theorem or_has (a b : UInt8) (k : Mask) : has (a ||| b) k ↔ has a k ∨ has b k := by
  simp [has, or_bit]
theorem union_models (a b : UInt8) (v : Mask) :
    models (a ||| b) v ↔ models a v ∨ models b v := by
  simp only [models, or_has]
  grind

-- Project one output bit through the row fold. Only the clause positions
-- in the single-bit contribution need finite reduction (eight possibilities each).
private def place (i : UInt32) (j : Nat) : UInt8 := (1 : UInt8) <<< (i ||| j.toUInt32).toUInt8

private theorem rowFold (i : UInt32) (d out : UInt8) (z : Mask) (js : List Nat) :
    bit (js.foldl (fun w j => if contains d j.toUInt32 then w ||| place i j else w) out) z =
      (bit out z || js.any (fun j => contains d j.toUInt32 && bit (place i j) z)) := by
  induction js generalizing out with
  | nil => simp
  | cons j js ih =>
    simp only [List.foldl_cons, List.any_cons, ih]
    cases contains d j.toUInt32 <;> simp [bit, UInt8.toBitVec_or, Bool.or_assoc]

private theorem placed : ∀ i j z : Mask,
    bit (place i.toNat.toUInt32 j.toNat) z = decide (i ||| j = z) := by decide +kernel

private theorem row_mem (i z : Mask) (b : BitVec 8) :
    has (BoundedProduct.mergedRow i.toNat.toUInt32 ⟨b⟩) z ↔
      ∃ j, has ⟨b⟩ j ∧ i ||| j = z := by
  change bit ((List.range 8).foldl
    (fun w j => if contains ⟨b⟩ j.toUInt32 then w ||| place i.toNat.toUInt32 j else w) 0) z = true ↔ _
  rw [rowFold, zero_bit, Bool.false_or, show List.range 8 = masks.map BitVec.toNat from rfl]
  simp [List.any_eq_true, mask_mem, source_bit, placed, has]

private def rowHits (a b : UInt8) (i : UInt32) (z : Mask) : Nat → Bool
  | 0 => false
  | k + 1 => (contains a i && bit (BoundedProduct.mergedRow i b) z) || rowHits a b (i+1) z k

private theorem merged_bits (a b out : UInt8) (i : UInt32) (z : Mask) (n : Nat) :
    bit (BoundedProduct.mergedRows a b i out n) z = (bit out z || rowHits a b i z n) := by
  induction n generalizing i out with
  | zero => simp [BoundedProduct.mergedRows, rowHits]
  | succ k ih =>
    rw [BoundedProduct.mergedRows, ih, rowHits]
    change (bit (if contains a i then out ||| BoundedProduct.mergedRow i b else out) z || _) = _
    cases contains a i <;> simp [or_bit, Bool.or_assoc]

theorem product_has (a b : UInt8) (z : Mask) :
    has (product a b) z ↔ ∃ i j, has a i ∧ has b j ∧ i ||| j = z := by
  have asList : rowHits a b 0 z 8 = masks.any (fun i =>
      contains a i.toNat.toUInt32 && bit (BoundedProduct.mergedRow i.toNat.toUInt32 b) z) := by
    rfl
  change bit (BoundedProduct.mergedRows a b 0 0 8) z = true ↔ _
  rw [merged_bits, zero_bit, Bool.false_or, asList, List.any_eq_true]
  simp only [mask_mem, true_and, source_bit a.toBitVec, Bool.and_eq_true]
  change (∃ i, has a i ∧ has (BoundedProduct.mergedRow i.toNat.toUInt32 b) z) ↔ _
  simp only [row_mem _ _ b.toBitVec]
  grind

theorem product_models (a b : UInt8) (v : Mask) :
    models (product a b) v ↔ models a v ∧ models b v := by
  simp only [models, product_has]
  constructor
  · rintro ⟨_, ⟨i, j, hi, hj, rfl⟩, h⟩
    exact ⟨⟨i, hi, (fits_or i j v).mp h |>.1⟩, ⟨j, hj, (fits_or i j v).mp h |>.2⟩⟩
  · rintro ⟨⟨i, hi, hv⟩, ⟨j, hj, hw⟩⟩
    exact ⟨i ||| j, ⟨i, j, hi, hj, rfl⟩, (fits_or i j v).mpr ⟨hv, hw⟩⟩

theorem coveredRun (a v : UInt8) (fuel : Nat) :
    clause_covered a v (fuel + 9) = some (holds a v) := holdsRun a v fuel

theorem coverRun (a : UInt8) (fuel : Nat) : dnf_covered a fuel = some (cover a) := rfl

theorem witness_eq (a b : UInt8) :
    witness a b = BoundedLattice.firstSetBit (a &&& ~~~cover b) 0 8 :=
  Option.some.inj (BoundedLattice.countermodel_eq_scan a b 0)

private theorem selected : ∀ w : BitVec 8, w ≠ 0 →
    has ⟨w⟩ (low (BoundedLattice.firstSetBit ⟨w⟩ 0 8)) := by
  unfold has
  decide +kernel

theorem earliest : ∀ (w : BitVec 8) (i : Mask), has ⟨w⟩ i →
    BoundedLattice.firstSetBit ⟨w⟩ 0 8 ≤ i.toNat.toUInt8 := by
  unfold has
  decide +kernel

theorem uncovered_has (a b : UInt8) (k : Mask) :
    has (a &&& ~~~cover b) k ↔ has a k ∧ ¬models b k := by
  change _ ↔ has a k ∧ ¬(∃ c, has b c ∧ c ||| k = k)
  rw [← cover_table b.toBitVec k]
  have bound : k.toNat < 8 := k.isLt
  simp [has, bit, UInt8.toBitVec_and, UInt8.toBitVec_not, bound]

theorem witness_models (a b : UInt8) (h : accepts a b ≠ true) :
    models a (low (witness a b)) ∧ ¬models b (low (witness a b)) := by
  have ne : (a &&& ~~~cover b).toBitVec ≠ 0 := by
    intro hz; apply h; unfold accepts
    exact beq_iff_eq.mpr (UInt8.toBitVec_inj.mp hz)
  have both := (uncovered_has a b _).mp (selected _ ne)
  rw [witness_eq]
  exact ⟨⟨_, both.1, fits_refl _⟩, both.2⟩

end Oak.BoundedScalarLaws
