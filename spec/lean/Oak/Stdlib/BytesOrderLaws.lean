import Oak.Stdlib.BytesLaws
import Init.Data.Array.Lex
import Init.Data.Order.FactoriesExtra

namespace Oak.Stdlib.Bytes

-- A matching prefix followed by a smaller byte, or by the end of only the
-- left view, witnesses Lean's lexicographic order on arrays.
private theorem lex_less (a b : Array UInt8) (k : Nat)
    (same : ∀ j < k, a.getD j 0 = b.getD j 0)
    (decides : (k < min a.size b.size ∧ a.getD k 0 < b.getD k 0) ∨
      (k = a.size ∧ a.size < b.size)) : a < b := by
  apply Array.lt_iff_exists.mpr
  rcases decides with ⟨inside, lt⟩ | ⟨rfl, shorter⟩
  · have ha : k < a.size := by omega
    have hb : k < b.size := by omega
    refine .inr ⟨k, ha, hb, fun j hj => ?_, ?_⟩
    · simpa [Array.getD_eq_getD_getElem?, Nat.lt_trans hj ha, Nat.lt_trans hj hb] using same j hj
    · simpa [Array.getD_eq_getD_getElem?, ha, hb] using lt
  · refine .inl ⟨Array.ext (by simp; omega) (fun j ja _ => ?_), shorter⟩
    simpa [Array.getD_eq_getD_getElem?, ja, Nat.lt_trans ja shorter] using same j ja

/-- For every pair of Oak-sized views, ordering terminates with the
lexicographic result when fuel exceeds the shorter length. -/
theorem order_spec (a b : Array UInt8) (fuel : Nat)
    (ha : a.size < 2^32) (hb : b.size < 2^32) (hf : min a.size b.size < fuel) :
    order a b fuel = some (if a < b then .Less else if a = b then .Equal else .Greater) := by
  obtain ⟨k, bound, same, stop⟩ :=
    first_stop (fun j => a.getD j 0 = b.getD j 0) (min a.size b.size)
  have aw := toUInt32_toNat_of_lt _ ha
  have bw := toUInt32_toNat_of_lt _ hb
  have kw := toUInt32_toNat_of_lt k (by omega)
  have width : (if a.size.toUInt32 < b.size.toUInt32 then a.size.toUInt32 else b.size.toUInt32).toNat
      = min a.size b.size := by
    split <;> simp_all [UInt32.lt_iff_toNat_lt] <;> omega
  have result := order_at_stop a b k.toUInt32 fuel
    (UInt32.le_iff_toNat_le.mpr (by rw [kw, width]; exact bound))
    (fun j hj => same j.toNat (by simpa [UInt32.lt_iff_toNat_lt, kw] using hj))
    (by rcases stop with end_ | diff
        · exact .inl (UInt32.toNat_inj.mp (by rw [kw, width, end_]))
        · exact .inr (by simpa [kw] using diff))
    (by omega)
  generalize (if a.size.toUInt32 < b.size.toUInt32 then a.size.toUInt32 else b.size.toUInt32) = n
    at result width
  simp only [UInt32.lt_iff_toNat_lt, ← UInt32.toNat_inj, kw, aw, bw, width] at result
  by_cases inside : k < min a.size b.size
  · have diff := stop.resolve_left (by omega)
    by_cases lt : a.getD k 0 < b.getD k 0
    · have lex := lex_less a b k same (.inl ⟨inside, lt⟩)
      simpa [-Array.getD_eq_getD_getElem?, inside, lt, lex] using result
    · have gt := UInt8.lt_of_le_of_ne (UInt8.not_lt.mp lt) (Ne.symm diff)
      have lex := lex_less b a k (fun j hj => (same j hj).symm) (.inl ⟨by omega, gt⟩)
      simpa [-Array.getD_eq_getD_getElem?, inside, lt, Std.Asymm.asymm _ _ lex,
        Ne.symm (Std.ne_of_lt lex)] using result
  · by_cases shorter : a.size < b.size
    · have lex := lex_less a b k same (.inr ⟨by omega, shorter⟩)
      simpa [inside, shorter, lex] using result
    · by_cases eq : a.size = b.size
      · have ident := Array.ext eq fun j ja jb => by
          simpa [Array.getD_eq_getD_getElem?, ja, jb] using same j (by omega)
        subst b
        simpa [Std.not_lt.mpr (Std.le_refl a)] using order_reflexive a fuel ha (by simpa using hf)
      · have lex := lex_less b a k (fun j hj => (same j hj).symm) (.inr ⟨by omega, by omega⟩)
        simpa [inside, shorter, eq, Std.Asymm.asymm _ _ lex, Ne.symm (Std.ne_of_lt lex)] using result

/-- A strict comparison succeeds exactly for the lexicographically smaller view. -/
theorem order_less_iff (a b : Array UInt8) (fuel : Nat)
    (ha : a.size < 2^32) (hb : b.size < 2^32) (hf : min a.size b.size < fuel) :
    order a b fuel = some .Less ↔ a < b := by
  rw [order_spec a b fuel ha hb hf]
  by_cases lt : a < b
  · simp [lt]
  · by_cases eq : a = b <;> simp [lt, eq]

/-- An equal result identifies views containing exactly the same bytes. -/
theorem order_equal_iff (a b : Array UInt8) (fuel : Nat)
    (ha : a.size < 2^32) (hb : b.size < 2^32) (hf : min a.size b.size < fuel) :
    order a b fuel = some .Equal ↔ a = b := by
  rw [order_spec a b fuel ha hb hf]
  split
  · rename_i lt
    simp [Std.ne_of_lt lt]
  · simp

theorem order_le_iff (a b : Array UInt8) (fuel : Nat)
    (ha : a.size < 2^32) (hb : b.size < 2^32) (hf : min a.size b.size < fuel) :
    order a b fuel ≠ some .Greater ↔ a ≤ b := by
  rw [order_spec a b fuel ha hb hf]
  rcases Std.lt_trichotomy a b with lt | eq | gt
  · simp [lt, Std.le_of_lt lt]
  · subst b
    simp [Std.not_lt.mpr (Std.le_refl a), Std.le_refl]
  · simp [Std.Asymm.asymm _ _ gt, Ne.symm (Std.ne_of_lt gt), Std.not_le.mpr gt]

theorem order_antisymmetric (a b : Array UInt8) (fuel : Nat)
    (ha : a.size < 2^32) (hb : b.size < 2^32) (hf : min a.size b.size < fuel)
    (ab : order a b fuel ≠ some .Greater) (ba : order b a fuel ≠ some .Greater) : a = b :=
  Std.le_antisymm ((order_le_iff a b fuel ha hb hf).mp ab)
    ((order_le_iff b a fuel hb ha (by omega)).mp ba)

theorem order_transitive (a b c : Array UInt8) (fuel : Nat)
    (ha : a.size < 2^32) (hb : b.size < 2^32) (hc : c.size < 2^32)
    (fab : min a.size b.size < fuel) (fbc : min b.size c.size < fuel) (fac : min a.size c.size < fuel)
    (ab : order a b fuel ≠ some .Greater) (bc : order b c fuel ≠ some .Greater) :
    order a c fuel ≠ some .Greater :=
  (order_le_iff a c fuel ha hc fac).mpr
    (Std.le_trans ((order_le_iff a b fuel ha hb fab).mp ab)
      ((order_le_iff b c fuel hb hc fbc).mp bc))

theorem order_less_transitive (a b c : Array UInt8) (fuel : Nat)
    (ha : a.size < 2^32) (hb : b.size < 2^32) (hc : c.size < 2^32)
    (fab : min a.size b.size < fuel) (fbc : min b.size c.size < fuel) (fac : min a.size c.size < fuel)
    (ab : order a b fuel = some .Less) (bc : order b c fuel = some .Less) :
    order a c fuel = some .Less :=
  (order_less_iff a c fuel ha hc fac).mpr
    (Std.lt_trans ((order_less_iff a b fuel ha hb fab).mp ab)
      ((order_less_iff b c fuel hb hc fbc).mp bc))

end Oak.Stdlib.Bytes
