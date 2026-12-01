import Oak.CNFLayout

/-! The packed unique-table word combines a node ID with the high bits of
its key hash. The allocator produces the contiguous low-bit index mask. -/
namespace Oak.BDDUnique
open Oak.CNFEmission

def hashWord (v low high : UInt32) : UInt32 := (hash3 v low high 0).getD 0

def packed (mask hash n : UInt32) := (hash &&& (mask ^^^ 4294967295)) ||| n

private theorem masks (m h n : UInt32) :
    (packed m h (n &&& m) &&& m = n &&& m) ∧
    (packed m h (n &&& m) ^^^ h = (n ^^^ h) &&& m) := by
  constructor <;> apply UInt32.toBitVec_inj.mp <;> ext i hi <;>
    simp only [packed,UInt32.toBitVec_and,UInt32.toBitVec_or,UInt32.toBitVec_xor,
      BitVec.getElem_and,BitVec.getElem_or,BitVec.getElem_xor]
  all_goals
    have ones : (4294967295 : UInt32).toBitVec[i] = true := BitVec.getElem_allOnes i hi
    rw [ones]; cases m.toBitVec[i] <;> cases h.toBitVec[i] <;> cases n.toBitVec[i] <;> decide

theorem split (m h n : UInt32) (fits : n &&& m = n) :
    packed m h n &&& m = n ∧ (packed m h n ^^^ h) ≤ m := by
  have a := masks m h n
  rw [fits] at a
  exact ⟨a.1,a.2 ▸ UInt32.and_le_right⟩

theorem nonzero (m h n : UInt32) (pos : n ≠ 0) (fits : n &&& m = n) : packed m h n ≠ 0 := by
  intro eq
  have e := (split m h n fits).1
  rw [eq, UInt32.zero_and] at e
  exact pos e.symm

private theorem loop_power {n p q fuel} (initial : ∃ k, p.toNat = 2^k)
    (room : n.toNat ≤ 2147483648) (r : next_pow2.loop1 n p fuel = some q) :
    (∃ k, q.toNat = 2^k) ∧ n.toNat ≤ q.toNat := by
  induction fuel generalizing p with
  | zero => contradiction
  | succ fuel ih =>
    by_cases more : p < n
    · have upper := UInt32.lt_iff_toNat_lt.mp more
      obtain ⟨k,hk⟩ := initial
      apply ih (p := p*2)
      · exact ⟨k+1,by rw [UInt32.toNat_mul, show (2:UInt32).toNat = 2 by rfl,
          Nat.mod_eq_of_lt (by omega), hk,Nat.pow_succ]⟩
      · simpa [next_pow2.loop1,more] using r
    · have eq : p=q := by simpa [next_pow2.loop1,more] using r
      subst q
      exact ⟨initial,UInt32.le_iff_toNat_le.mp (UInt32.not_lt.mp more)⟩

/-- The allocated size is a power of two and covers the requested indices. -/
theorem next_pow2_size {n q : UInt32} {fuel : Nat} (room : n.toNat ≤ 2147483648)
    (run : next_pow2 n fuel = some q) : (∃ k, q.toNat = 2^k) ∧ n.toNat ≤ q.toNat :=
  loop_power (p := 1) ⟨0,rfl⟩ room (by simpa [next_pow2] using run)

theorem fits {n cap q fuel : _} (small : cap.toNat ≤ 1073741824) (node : n < cap)
    (r : next_pow2 (cap*2) fuel = some q) : n &&& (q-1) = n := by
  have dbl : (cap*2).toNat = cap.toNat*2 := by
    rw [UInt32.toNat_mul, show (2:UInt32).toNat=2 by rfl, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨⟨k,pow⟩,hi⟩ := next_pow2_size (n := cap*2) (by rw [dbl]; omega) r
  have pos := Nat.two_pow_pos k
  have sub : (1:UInt32) ≤ q := UInt32.le_iff_toNat_le.mpr (by change 1 ≤ q.toNat; omega)
  have lt := UInt32.lt_iff_toNat_lt.mp node
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_and,UInt32.toNat_sub_of_le _ _ sub,pow]
  exact Nat.and_two_pow_sub_one_of_lt_two_pow (by omega)

end Oak.BDDUnique
