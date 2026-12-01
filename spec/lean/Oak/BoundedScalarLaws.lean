import Oak.BoundedLawsExtracted
import Oak.BoundedProduct

namespace Oak.BoundedScalarLaws
open BoundedLawsExtracted

private theorem mergeSome (p : Prop) [Decidable p] (x y : α) :
    (if p then some x else some y) = some (if p then x else y) := by
  split <;> rfl

/-- Denotation at a valuation, read from the eight source loop iterations. -/
def holds (d v : UInt8) : Bool := (BoundedLawsExtracted.dnf_holds d v 9).getD false

theorem holdsRun (d v : UInt8) (fuel : Nat) :
    BoundedLawsExtracted.dnf_holds d v (fuel + 9) = some (holds d v) := by
  simp [holds, BoundedLawsExtracted.dnf_holds, BoundedLawsExtracted.dnf_holds.loop1, BoundedLawsExtracted.dnf_has, BoundedLawsExtracted.clause_holds,
    mergeSome, bind, pure, Option.bind]

/-- Word of all unions of a left and a right clause. -/
def product (a b : UInt8) : UInt8 := Oak.BoundedProduct.mergedRows a b 0 0 8

theorem productRun (a b : UInt8) (fuel : Nat) :
    BoundedLawsExtracted.dnf_product a b (fuel + 9) = some (product a b) := by
  exact Oak.BoundedProduct.product_exact a b fuel

end Oak.BoundedScalarLaws
