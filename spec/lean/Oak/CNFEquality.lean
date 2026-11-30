import Oak.CNFEqualityExtracted
import Oak.CNFFolds

/-! Equality scans the most significant lane first. Its clause-mode prefix
contains only identical edges; each removed iteration is an exact state
identity for both CNF applications, including node and clause budgets. -/
namespace Oak.CNFEquality
open Oak.CNFEmission Oak.CNFEqualityExtracted

abbrev edge (a : Bits) (i : Nat) := a.at_.getD i 0
abbrev Clean (l : Layout) (m : Array UInt32) := m.getD (l.state_at+STATE_EXCEEDED).toNat 0 = 0
abbrev Clauses (l : Layout) (m : Array UInt32) := m.getD (l.state_at+CNFEqualityExtracted.STATE_MODE).toNat 0 = 1

structure Remaining (a b : Bits) (w n : UInt32) : Prop where
  bound : n.toNat ≤ w.toNat
  equal : ∀ i, n.toNat ≤ i → i < w.toNat → edge a i = edge b i
  boundary : n = 0 ∨ edge a (n-1).toNat ≠ edge b (n-1).toNat

private theorem subNat (i : UInt32) (hi : 0 < i.toNat) : (i-1).toNat = i.toNat-1 :=
  UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by change 1 ≤ i.toNat; omega))

/-- Term admission bounds the active width to 64, the fixed capacity of each
Oak Bits value. Every executed prefix comparison therefore reads live lanes.
The zero-width guard performs no read. -/
theorem lane_address (a b : Bits) (w i : UInt32) (left : a.at_.size = 64)
    (right : b.at_.size = 64) (width : w.toNat ≤ 64) (live : 0 < i.toNat) (inside : i.toNat ≤ w.toNat) :
    (i-1).toNat < a.at_.size ∧ (i-1).toNat < b.at_.size := by
  rw [subNat i live,left,right]; omega

/-- The actual cursor scan returns zero or the position just past the first
unequal edge. All omitted lanes agree, even for nonterminal literal edges. -/
theorem cursor (a b : Bits) (w : UInt32) (fuel : Nat) (enough : w.toNat < fuel) :
    ∃ n, cnf_equality_width a b w fuel = some n ∧ Remaining a b w n := by
  suffices go : ∃ n, cnf_equality_width.loop1 a b w fuel = some n ∧ Remaining a b w n by
    obtain ⟨n,run,h⟩ := go
    exact ⟨n,by simp only [cnf_equality_width,run],h⟩
  induction fuel generalizing w with
  | zero => omega
  | succ fuel ih =>
    by_cases live : 0<w
    · have pos := UInt32.lt_iff_toNat_lt.mp live
      have lo := subNat w pos
      by_cases same : edge a (w-1).toNat = edge b (w-1).toNat
      · obtain ⟨n,run,h⟩ := ih (w-1) (by omega)
        refine ⟨n,by simpa only [cnf_equality_width.loop1,live,decide_true,same,edge,beq_self_eq_true,Bool.and_self,if_true] using run,?_⟩
        refine ⟨by have := h.bound; omega,fun i low high => ?_,h.boundary⟩
        by_cases end_ : i=(w-1).toNat
        · simpa only [end_] using same
        · exact h.equal i low (by omega)
      · refine ⟨w,by simp only [cnf_equality_width.loop1,live,decide_true,Bool.true_and,beq_iff_eq,if_neg same,Option.pure_def],?_⟩
        exact ⟨by omega,fun i low high => by omega,Or.inr same⟩
    · have z : w=0 := UInt32.toNat_inj.mp (by simp only [UInt32.lt_iff_toNat_lt,UInt32.toNat_zero] at live ⊢; omega)
      subst w
      exact ⟨0,by simp [cnf_equality_width.loop1],⟨by simp,fun i lo hi => by simp at hi,Or.inl rfl⟩⟩

/-- Both operations of a removed production iteration fold without writing
any memory, including for equal symbolic and complemented edges. -/
theorem same_lane (l : Layout) (m : Array UInt32) (x : UInt32) (fuel : Nat) :
    cnf_apply l m OP_XOR x x fuel = some (0,m) ∧ cnf_apply l m OP_AND 1 1 fuel = some (1,m) := by
  constructor
  · apply Oak.CNFFolds.apply_folded
    · by_cases zero : x=0 <;> by_cases one : x=1 <;> simp_all [terminal_case,OP_XOR,OP_AND,OP_OR,BDD_TRUE,BDD_FALSE]
    · decide +kernel
  · apply Oak.CNFFolds.apply_folded
    · rfl
    · decide +kernel

private theorem loops (l : Layout) (m : Array UInt32) (a b : Bits) (eq i : UInt32) (stop : Bool) (fuel : Nat) :
    full_bit_equality.loop1 l m a b eq i stop fuel = bit_equality.loop1 l m a b eq i stop fuel := by
  induction fuel generalizing m eq i stop with
  | zero => rfl
  | succ fuel ih => simp only [full_bit_equality.loop1,bit_equality.loop1,ih]

/-- Beginning at the original width consumes exactly one extra loop fuel unit
per omitted lane and reaches the identical remaining loop state. The suffix
may allocate, exhaust the budget, refuse, or finish. -/
theorem skip (l : Layout) (m : Array UInt32) (a b : Bits) (w n : UInt32)
    (clean : Clean l m) (width : n.toNat ≤ w.toNat)
    (same : ∀ i, n.toNat ≤ i → i < w.toNat → edge a i = edge b i) (fuel : Nat) :
    full_bit_equality.loop1 l m a b 1 w false (fuel+(w.toNat-n.toNat)) =
      bit_equality.loop1 l m a b 1 n false fuel := by
  rw [loops]
  generalize delta : w.toNat-n.toNat = d
  induction d generalizing w with
  | zero =>
    have eq : w=n := UInt32.toNat_inj.mp (by omega)
    simp [eq]
  | succ d ih =>
    have pos : 0<w.toNat := by omega
    have go : 0<w := UInt32.lt_iff_toNat_lt.mpr pos
    have lo := subNat w pos
    have agree := same (w-1).toNat (by omega) (by omega)
    obtain ⟨xor,and_⟩ := same_lane l m (edge b (w-1).toNat) (fuel+d)
    rw [Nat.add_succ, bit_equality.loop1]
    simp only [go,decide_true,Bool.not_false,Bool.and_self,if_true,apply,agree,xor,bdd_not,show (0:UInt32) ^^^ 1 = 1 by rfl,and_,
      exceeded,clean,show ((0:UInt32) != 0) = false by rfl,bind,Option.bind_some,Option.pure_def]
    exact ih (w-1) (by omega) (fun i low high => same i low (by omega)) (by omega)


/-- The two actual return paths have the same literal, memory and budget state
(including refusal). Fuel models recursive unfolding only. The full scan is
given one extra unit per skipped iteration to run the identical suffix. -/
theorem execution (l : Layout) (m : Array UInt32) (bare : UInt32) (a b : Bits) (w : UInt32)
    (fuel : Nat) (mode : Clauses l m) (clean : Clean l m) (enough : w.toNat < fuel) :
    ∃ n, Remaining a b w n ∧
      bit_equality l m bare a b w fuel = full_bit_equality l m bare a b w (fuel+(w.toNat-n.toNat)) := by
  obtain ⟨n,init,remaining⟩ := cursor a b w fuel enough
  obtain shift := skip l m a b w n clean remaining.bound remaining.equal fuel
  refine ⟨n,remaining,?_⟩
  simp only [bit_equality,full_bit_equality,exceeded,mode,clean,BDD_TRUE,show ((0:UInt32) != 0) = false by rfl,
    Bool.not_false,beq_self_eq_true,Bool.and_self,if_true,init,Option.pure_def,bind,Option.bind_some,shift,bdd_not]

/-- On an exhausted input the historical first iteration must execute because
its stop branch returns the accumulator before the optional negation. -/
theorem exhausted (l : Layout) (m : Array UInt32) (bare : UInt32) (a b : Bits) (w : UInt32)
    (fuel : Nat) (spent : ¬ Clean l m) :
    bit_equality l m bare a b w fuel = full_bit_equality l m bare a b w fuel := by
  unfold Clean at spent
  have h : (m.getD (l.state_at+STATE_EXCEEDED).toNat 0 != 0) = true := by
    exact bne_iff_ne.mpr spent
  simp only [bit_equality,full_bit_equality,exceeded,h,Bool.and_false,Bool.not_true,
    Bool.false_eq_true,if_false,loops,Option.pure_def,bind,Option.bind_some]

/-- The optimization's dispatch selects the historical width for every
non-clause mode. The compiled differential also exercises the real BDD engine. -/
theorem other_mode (l : Layout) (m : Array UInt32) (bare : UInt32) (a b : Bits) (w : UInt32)
    (fuel : Nat) (mode : ¬ Clauses l m) :
    bit_equality l m bare a b w fuel = full_bit_equality l m bare a b w fuel := by
  unfold Clauses at mode
  have h : (m.getD (l.state_at+CNFEqualityExtracted.STATE_MODE).toNat 0 == 1) = false := beq_eq_false_iff_ne.mpr mode
  simp only [bit_equality,full_bit_equality,exceeded,h,Bool.false_and,
    Bool.false_eq_true,if_false,loops,Option.pure_def,bind,Option.bind_some]

end Oak.CNFEquality
