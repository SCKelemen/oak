import Oak.BoundedProduct

open Oak.BoundedProduct

-- Clauses 1 and 2, multiplied by themselves: retain both singleton
-- clauses and their joint clause 3 in the exact result word.
example : dnf_product 6 6 9 = some 14 := by decide +kernel
example : dnf_product 255 0 9 = some 0 := by decide +kernel
example : dnf_product 1 173 9 = some 173 := by decide +kernel
example : dnf_product 255 255 8 = none := by decide +kernel
example (l r : UInt8) (extra : Nat) :
    dnf_product l r (extra + 9) = some (mergedRows l r 0 0 8) :=
  product_exact l r extra

/-- info: 'Oak.BoundedProduct.product_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Oak.BoundedProduct.product_exact
