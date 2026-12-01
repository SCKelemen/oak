import Oak.BoundedProductExtracted

/-! Exact words of the three-atom DNF Cartesian union product. -/

namespace Oak.BoundedProduct

private def present (d : UInt8) (a : UInt32) : Bool :=
  ((d.toUInt32 >>> a) &&& 1) == 1

/-- All merged masks a | b for the clauses b present on the right. -/
def mergedRow (a : UInt32) (right : UInt8) : UInt8 :=
  (List.range 8).foldl (fun out b =>
    if present right (UInt32.ofNat b) then
      out ||| ((1 : UInt8) <<< (a ||| UInt32.ofNat b).toUInt8)
    else out) 0

/-- Visit each left clause and union its Cartesian product row. -/
def mergedRows (left right : UInt8) (a : UInt32) (out : UInt8) : Nat → UInt8
  | 0 => out
  | k + 1 => mergedRows left right (a + 1)
      (if present left a then out ||| mergedRow a right else out) k

private def forced (a : UInt32) (d : UInt8) : UInt8 :=
  let v := if (a &&& 1) != 0 then (d ||| (d <<< 1)) &&& 0xaa else d
  let v := if (a &&& 2) != 0 then (v ||| (v <<< 2)) &&& 0xcc else v
  if (a &&& 4) != 0 then (v ||| (v <<< 4)) &&& 0xf0 else v

set_option maxRecDepth 8192 in
set_option maxHeartbeats 32000000 in
private theorem all_rows : ∀ a : Fin 8, ∀ d : Fin 256,
    forced (UInt32.ofNat a.val) (UInt8.ofNat d.val) =
      mergedRow (UInt32.ofNat a.val) (UInt8.ofNat d.val) := by decide +kernel

private theorem forced_eq (a : UInt32) (d : UInt8) (ha : a.toNat < 8) :
    forced a d = mergedRow a d := by
  simpa using all_rows ⟨a.toNat, ha⟩ ⟨d.toNat, d.toNat_lt⟩

private theorem step (left right out : UInt8) (a : UInt32) (fuel : Nat) (ha : a < 8) :
    dnf_product.loop1 left right out a (fuel + 1) =
      dnf_product.loop1 left right (if present left a then out ||| forced a right else out)
        (a + 1) fuel := by
  by_cases h1 : a &&& 1 = 0 <;> by_cases h2 : a &&& 2 = 0 <;>
    by_cases h4 : a &&& 4 = 0 <;> by_cases live : (left.toUInt32 >>> a) &&& 1 = 1 <;>
    simp [dnf_product.loop1, ha, dnf_has, present, forced, h1, h2, h4, live,
      dnf_force_atom1, dnf_force_atom2, dnf_force_atom4, bind, pure, Option.bind]

private theorem loop_exact (left right out : UInt8) (a : UInt32) (count fuel : Nat)
    (bound : a.toNat + count = 8) :
    dnf_product.loop1 left right out a (fuel + count + 1) =
      some (mergedRows left right a out count, 8) := by
  induction count generalizing a out with
  | zero =>
    have last : a = 8 := UInt32.toNat_inj.mp (by simpa using bound)
    simp [last, dnf_product.loop1, mergedRows]
  | succ k ih =>
    have lt : a.toNat < 8 := by omega
    have next : (a + 1).toNat + k = 8 := by
      simp [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega : a.toNat + 1 < 2 ^ 32)]
      omega
    rw [show fuel + (k + 1) + 1 = (fuel + k + 1) + 1 by omega,
      step left right out a _ (UInt32.lt_iff_toNat_lt.mpr lt), forced_eq a right lt]
    exact ih _ _ next

/-- The actual extracted product returns exactly the union of the 64 possible
pair contributions. Nine fuel checks cover the eight rows and the loop exit. -/
theorem product_exact (left right : UInt8) (fuel : Nat) :
    dnf_product left right (fuel + 9) = some (mergedRows left right 0 0 8) := by
  have h := loop_exact left right 0 0 8 fuel (by decide)
  simp [dnf_product, h]

end Oak.BoundedProduct
