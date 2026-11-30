import Oak.Stdlib.BytesExtracted

namespace Oak.Stdlib.Bytes

namespace OrderWords

private def pack (f : Nat → UInt8) : UInt64 :=
  (f 0).toUInt64 <<< 56 ||| (f 1).toUInt64 <<< 48 ||| (f 2).toUInt64 <<< 40 |||
  (f 3).toUInt64 <<< 32 ||| (f 4).toUInt64 <<< 24 ||| (f 5).toUInt64 <<< 16 |||
  (f 6).toUInt64 <<< 8 ||| (f 7).toUInt64

def word (s : Array UInt8) (i : Nat) := pack (fun j => s.getD (i+j) 0)

theorem word_read (s : Array UInt8) (i : UInt32) (f : Nat) (fits : i.toNat+8 ≤ s.size) :
    order_word s i f = some (word s i.toNat) := by
  have lane (j : Nat) (h : j < 8) :
      (s.extract i.toNat (i.toNat+8)).getD j 0 = s.getD (i.toNat+j) 0 := by
    rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_extract,
      if_pos (by omega)]
  simp (disch := decide) only [order_word, UInt32.reduceToNat, word, pack, lane]
  rfl

-- Nonoverlapping byte fields add as ordinary base-256 digits.
private theorem pack_nat (a : Nat → UInt8) :
    (pack a).toNat =
      (a 0).toNat * 2^56 + (a 1).toNat * 2^48 + (a 2).toNat * 2^40 + (a 3).toNat * 2^32 +
      (a 4).toNat * 2^24 + (a 5).toNat * 2^16 + (a 6).toNat * 2^8 + (a 7).toNat := by
  simp only [pack, UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64,
    UInt64.reduceToNat, Nat.reduceMod, Nat.or_assoc]
  simp (disch := (simp only [Nat.shiftLeft_eq, Nat.reducePow]; grind only [UInt8.toNat_lt])) only
    [Nat.mod_eq_of_lt, ← Nat.shiftLeft_add_eq_or_of_lt]
  simp only [Nat.shiftLeft_eq, Nat.add_assoc]

-- The most significant unequal byte decides unsigned comparison of the pack.
private theorem pack_lt (a b : Nat → UInt8) :
    pack a < pack b ↔
      a 0 < b 0 ∨ a 0 = b 0 ∧ (a 1 < b 1 ∨ a 1 = b 1 ∧ (a 2 < b 2 ∨ a 2 = b 2 ∧
      (a 3 < b 3 ∨ a 3 = b 3 ∧ (a 4 < b 4 ∨ a 4 = b 4 ∧ (a 5 < b 5 ∨ a 5 = b 5 ∧
      (a 6 < b 6 ∨ a 6 = b 6 ∧ a 7 < b 7)))))) := by
  simp only [UInt64.lt_iff_toNat_lt, pack_nat, UInt8.lt_iff_toNat_lt, ← UInt8.toNat_inj, Nat.reducePow]
  grind only [UInt8.toNat_lt]

private theorem equal_word (a b : Array UInt8) (i : Nat)
    (eq : ∀ j < 8, a.getD (i+j) 0 = b.getD (i+j) 0) : word a i = word b i := by
  simp (disch := decide) only [word, pack, eq]

private theorem less_word (a b : Array UInt8) (i d : Nat) (small : d < 8)
    (eq : ∀ j < d, a.getD (i+j) 0 = b.getD (i+j) 0)
    (lt : a.getD (i+d) 0 < b.getD (i+d) 0) : word a i < word b i := by
  apply (pack_lt _ _).2
  have idx : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
  rcases idx with h|h|h|h|h|h|h|h <;> subst d <;>
    simp (disch := decide) only [eq, lt, or_true, true_or, eq_self, true_and]

/-- Equality through n covers both complete words, including their overlap. -/
theorem equal_windows (a b : Array UInt8) (n : Nat) (hn : 8 ≤ n)
    (eq : ∀ j < n, a.getD j 0 = b.getD j 0) :
    word a 0 = word b 0 ∧ word a (n-8) = word b (n-8) := by
  constructor <;> apply equal_word <;> intro j hj <;> apply eq <;> omega

/-- A difference in the first window decides immediately. Otherwise the last
window contains the difference because the two windows cover the prefix. -/
theorem less_windows (a b : Array UInt8) (n k : Nat) (hn : n ≤ 16) (hk : k < n)
    (eq : ∀ j < k, a.getD j 0 = b.getD j 0) (lt : a.getD k 0 < b.getD k 0) :
    word a 0 < word b 0 ∨ (word a 0 = word b 0 ∧ word a (n-8) < word b (n-8)) := by
  by_cases head : k < 8
  · exact .inl (less_word a b 0 k head (by simpa using eq) (by simpa using lt))
  · right
    constructor
    · apply equal_word
      intro j hj
      apply eq
      omega
    · apply less_word a b (n-8) (k-(n-8)) (by omega)
      · intro j hj
        apply eq
        omega
      · simpa [show n-8+(k-(n-8)) = k by omega] using lt

end OrderWords
end Oak.Stdlib.Bytes
