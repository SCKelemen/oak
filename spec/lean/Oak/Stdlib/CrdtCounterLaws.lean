import Oak.CausalFrontier
import Oak.CausalFrontierRefinement
import Oak.Stdlib.CrdtLattice
import Oak.Stdlib.CrdtRegisterLaws

/-!
# Oak.Stdlib.CrdtCounterLaws — version vectors and counters of the extracted `crdt` package

Theorems about the extraction (`Oak/Stdlib/CrdtExtracted.lean`) of the
version-vector merge and the G-Counter and PN-Counter of `stdlib/crdt.oak`
(Shapiro et al. 2011, sections 3.1.1 and 3.1.2), by induction over the
extracted loops, for every array below the `u32` index range and every fuel
above its length:

* `vv_merge` (hence `gcounter_merge` and `pncounter_merge`) returns the
  pointwise maximum `vvJoin`, leaves the destination unchanged on a length
  mismatch, and `vvJoin` is commutative, associative and idempotent on
  vectors of one length;
* the refinement: read as `Oak.CausalFrontier` frontiers, `vvJoin` is the
  frontier join, so the lattice laws of that model are laws of the code;
* `gcounter_inc` is inflationary and checked: it adds exactly `amount` to one
  word or reports the overflow and stores nothing;
* `vv_sum` (`gcounter_value`) is the sum of the per-actor words saturated at
  `2^64 - 1`, and is monotone in the pointwise order;
* `gcounter_apply_delta` is the merge with the single-entry delta state;
* `pn_difference` is the difference of its arguments clamped to the `i64`
  range.
-/

namespace Oak.Stdlib.Crdt

open Oak.CausalFrontier

/-! ## Array facts -/

theorem size_toUInt32 {α : Type} (xs : Array α) (h : xs.size < 2 ^ 32) :
    (xs.size.toUInt32).toNat = xs.size := by
  show (UInt32.ofNat _).toNat = _
  rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt h

theorem getD_eq_getElem (xs : Array UInt64) (k : Nat) (hk : k < xs.size) : xs.getD k 0 = xs[k] := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hk, Option.getD_some]

theorem getD_of_ge (xs : Array UInt64) (k : Nat) (hk : xs.size ≤ k) : xs.getD k 0 = 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hk, Option.getD_none]

/-- Reads after one store. -/
theorem getD_setIfInBounds (xs : Array UInt64) (i k : Nat) (v : UInt64) :
    (xs.setIfInBounds i v).getD k 0 = if i = k ∧ i < xs.size then v else xs.getD k 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases h : i = k
  · subst h
    by_cases hi : i < xs.size
    · simp [hi]
    · simp [hi, getD_of_ge xs i (by omega)]
  · simp [h, Array.getD_eq_getD_getElem?]

/-- Two arrays of one size that read the same are equal. -/
theorem ext_getD {xs ys : Array UInt64} (hsize : xs.size = ys.size)
    (h : ∀ k, k < xs.size → xs.getD k 0 = ys.getD k 0) : xs = ys := by
  apply Array.ext hsize
  intro k hk hk'
  rw [← getD_eq_getElem xs k hk, ← getD_eq_getElem ys k hk']
  exact h k hk

/-! ## The vector join -/

/-- The pointwise maximum of two vectors: what `vv_merge` leaves in the
destination. -/
def vvJoin (dst src : Array UInt64) : Array UInt64 :=
  Array.ofFn (n := dst.size) fun k => maxJoin (dst.getD k.val 0) (src.getD k.val 0)

theorem vvJoin_size (dst src : Array UInt64) : (vvJoin dst src).size = dst.size := by
  simp [vvJoin]

theorem vvJoin_getD (dst src : Array UInt64) (k : Nat) (hk : k < dst.size) :
    (vvJoin dst src).getD k 0 = maxJoin (dst.getD k 0) (src.getD k 0) := by
  rw [getD_eq_getElem _ k (by rw [vvJoin_size]; exact hk)]
  simp [vvJoin, Array.getElem?_eq_getElem hk]

/-- The merge loop: positions from `i` on become the pointwise maximum,
positions before `i` are kept. -/
theorem vv_merge_loop_spec (src : Array UInt64) (fuel : Nat) : ∀ (dst : Array UInt64) (i : UInt32),
    dst.size < 2 ^ 32 → i.toNat ≤ dst.size → dst.size - i.toNat < fuel →
    ∃ dst' i', vv_merge.loop1 dst src i fuel = some (dst', i') ∧ dst'.size = dst.size ∧
      ∀ k, dst'.getD k 0 =
        if i.toNat ≤ k ∧ k < dst.size then maxJoin (dst.getD k 0) (src.getD k 0) else dst.getD k 0 := by
  induction fuel with
  | zero => intro dst i _ _ hf; omega
  | succ fuel ih =>
    intro dst i hsmall hi hf
    unfold vv_merge.loop1
    have hsz := size_toUInt32 dst hsmall
    by_cases hlt : i.toNat < dst.size
    · have hc : decide (i < dst.size.toUInt32) = true := by
        apply decide_eq_true; rw [UInt32.lt_iff_toNat_lt, hsz]; exact hlt
      simp only [hc, ↓reduceIte]
      have hi1 : (i + 1).toNat = i.toNat + 1 := by
        rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 by decide]
        exact Nat.mod_eq_of_lt (by omega)
      have hstep : (if decide (dst.getD i.toNat 0 < src.getD i.toNat 0) = true then src.getD i.toNat 0
          else dst.getD i.toNat 0) = maxJoin (dst.getD i.toNat 0) (src.getD i.toNat 0) := by
        simp [maxJoin]
      rw [hstep]
      obtain ⟨dst', i', heq, hsize, hread⟩ :=
        ih (dst.setIfInBounds i.toNat (maxJoin (dst.getD i.toNat 0) (src.getD i.toNat 0))) (i + 1)
          (by rw [Array.size_setIfInBounds]; exact hsmall)
          (by rw [Array.size_setIfInBounds, hi1]; omega)
          (by rw [Array.size_setIfInBounds, hi1]; omega)
      refine ⟨dst', i', heq, by rw [hsize, Array.size_setIfInBounds], ?_⟩
      intro k
      rw [hread k, Array.size_setIfInBounds, hi1, getD_setIfInBounds]
      by_cases hk : i.toNat = k
      · subst hk
        rw [if_neg (by omega), if_pos ⟨rfl, hlt⟩, if_pos ⟨Nat.le_refl _, hlt⟩]
      · by_cases hk2 : i.toNat + 1 ≤ k ∧ k < dst.size
        · rw [if_pos hk2, if_neg (by omega), if_pos (by omega)]
        · rw [if_neg hk2, if_neg (by omega), if_neg (by omega)]
    · have hc : decide (i < dst.size.toUInt32) = false := by
        apply decide_eq_false; rw [UInt32.lt_iff_toNat_lt, hsz]; exact hlt
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      refine ⟨dst, i, rfl, rfl, ?_⟩
      intro k
      rw [if_neg (by omega)]

/-- **`vv_merge` computes the pointwise maximum** in place and returns the
word count. -/
theorem vv_merge_spec (dst src : Array UInt64) (hsmall : dst.size < 2 ^ 32)
    (hsize : src.size = dst.size) (fuel : Nat) (hf : dst.size < fuel) :
    vv_merge dst src fuel = some (.Ok dst.size.toUInt32, vvJoin dst src) := by
  obtain ⟨dst', i', heq, hsize', hread⟩ :=
    vv_merge_loop_spec src fuel dst 0 hsmall (by simp) (by simpa using hf)
  have hout : dst' = vvJoin dst src := by
    apply ext_getD (by rw [hsize', vvJoin_size])
    intro k hk
    rw [hread k, vvJoin_getD dst src k (by omega)]
    simp; omega
  unfold vv_merge
  simp [hsize, heq, hout, vvJoin_size]

/-- A length mismatch is reported and the destination is left unchanged. -/
theorem vv_merge_mismatch (dst src : Array UInt64) (hsmall : dst.size < 2 ^ 32)
    (hsrc : src.size < 2 ^ 32) (hsize : src.size ≠ dst.size) (fuel : Nat) :
    vv_merge dst src fuel = some (.Err .ShapeMismatch, dst) := by
  have hne : (src.size.toUInt32 == dst.size.toUInt32) = false := by
    apply beq_false_of_ne
    intro h
    apply hsize
    rw [← size_toUInt32 src hsrc, ← size_toUInt32 dst hsmall, h]
  unfold vv_merge
  simp [hne]

/-- The G-Counter and PN-Counter merges are the vector merge. -/
theorem gcounter_merge_spec (dst src : Array UInt64) (hsmall : dst.size < 2 ^ 32)
    (hsize : src.size = dst.size) (fuel : Nat) (hf : dst.size < fuel) :
    gcounter_merge dst src fuel = some (.Ok dst.size.toUInt32, vvJoin dst src) := by
  unfold gcounter_merge
  simp [vv_merge_spec dst src hsmall hsize fuel hf]

theorem gcounter_merge_mismatch (dst src : Array UInt64) (hsmall : dst.size < 2 ^ 32)
    (hsrc : src.size < 2 ^ 32) (hsize : src.size ≠ dst.size) (fuel : Nat) :
    gcounter_merge dst src fuel = some (.Err .ShapeMismatch, dst) := by
  unfold gcounter_merge
  simp [vv_merge_mismatch dst src hsmall hsrc hsize fuel]

/-! ## The lattice laws of the vector join -/

theorem vvJoin_comm (a b : Array UInt64) (h : a.size = b.size) : vvJoin a b = vvJoin b a := by
  apply ext_getD (by rw [vvJoin_size, vvJoin_size, h])
  intro k hk
  rw [vvJoin_size] at hk
  rw [vvJoin_getD a b k hk, vvJoin_getD b a k (by omega), maxJoin_comm]

theorem vvJoin_assoc (a b c : Array UInt64) (hab : a.size = b.size) :
    vvJoin (vvJoin a b) c = vvJoin a (vvJoin b c) := by
  apply ext_getD (by simp [vvJoin_size])
  intro k hk
  simp only [vvJoin_size] at hk
  rw [vvJoin_getD _ c k (by rw [vvJoin_size]; exact hk), vvJoin_getD a b k hk,
    vvJoin_getD a _ k hk, vvJoin_getD b c k (by omega), maxJoin_assoc]

theorem vvJoin_idem (a : Array UInt64) : vvJoin a a = a := by
  apply ext_getD (vvJoin_size a a)
  intro k hk
  rw [vvJoin_size] at hk
  rw [vvJoin_getD a a k hk, maxJoin_idem]

/-- Merge is inflationary: no word decreases. -/
theorem vvJoin_ge_left (a b : Array UInt64) (k : Nat) : a.getD k 0 ≤ (vvJoin a b).getD k 0 := by
  by_cases hk : k < a.size
  · rw [vvJoin_getD a b k hk]; exact maxJoin_inflationary _ _
  · rw [getD_of_ge a k (by omega), getD_of_ge _ k (by rw [vvJoin_size]; omega)]
    exact UInt64.le_iff_toNat_le.mpr (Nat.le_refl _)

/-! ## Refinement to `Oak.CausalFrontier` -/

/-- A word vector read as a causal frontier over `n` actors. -/
def toFrontier (n : Nat) (a : Array UInt64) : Frontier n := fun i => (a.getD i.val 0).toNat

/-- **Refinement.** The vector `vv_merge` computes is, read as frontiers,
the join of `Oak.CausalFrontier`: the normative model's lattice laws are
laws of the extracted code. -/
theorem vvJoin_refines (n : Nat) (a b : Array UInt64) (h : a.size = b.size) :
    toFrontier n (vvJoin a b) = join (toFrontier n a) (toFrontier n b) := by
  funext i
  simp only [toFrontier, join_apply]
  by_cases hk : i.val < a.size
  · rw [vvJoin_getD a b i.val hk, maxJoin_toNat]
  · rw [getD_of_ge _ i.val (by rw [vvJoin_size]; omega), getD_of_ge a i.val (by omega),
      getD_of_ge b i.val (by omega)]
    simp

/-- The pointwise order of the code is the frontier order. -/
theorem toFrontier_le (n : Nat) (a b : Array UInt64) :
    LE (toFrontier n a) (toFrontier n b) ↔ ∀ k, k < n → a.getD k 0 ≤ b.getD k 0 := by
  constructor
  · intro h k hk; exact UInt64.le_iff_toNat_le.mpr (h ⟨k, hk⟩)
  · intro h i; exact UInt64.le_iff_toNat_le.mp (h i.val i.isLt)

/-- The frontier model as a `Semilattice`, so `Semilattice.converges` is
strong eventual consistency for G-Counters and version vectors. -/
def frontierLattice (n : Nat) : Semilattice (Frontier n) where
  join := join
  comm := join_commutative
  assoc := join_associative
  idem := join_idempotent

/-- A PN-Counter is a pair of G-Counters merged componentwise. -/
def pnLattice (n : Nat) : Semilattice (Frontier n × Frontier n) :=
  Semilattice.prod (frontierLattice n) (frontierLattice n)

/-! ## Increment -/

/-- **`gcounter_inc`**: an out-of-range actor and an increment that would
pass `2^64 - 1` are reported with the state unchanged; otherwise exactly
`amount` is added to the actor's word and nothing else moves. -/
theorem gcounter_inc_spec (state : Array UInt64) (actor : UInt32) (amount : UInt64) (fuel : Nat)
    (hsmall : state.size < 2 ^ 32) :
    (state.size ≤ actor.toNat ∧ gcounter_inc state actor amount fuel = some (.Err .ActorOutOfRange, state)) ∨
    (actor.toNat < state.size ∧ 2 ^ 64 ≤ (state.getD actor.toNat 0).toNat + amount.toNat ∧
      gcounter_inc state actor amount fuel = some (.Err .Overflow, state)) ∨
    (actor.toNat < state.size ∧ (state.getD actor.toNat 0).toNat + amount.toNat < 2 ^ 64 ∧
      ∃ out, gcounter_inc state actor amount fuel = some (.Ok (out.getD actor.toNat 0), out) ∧
        out.size = state.size ∧
        (out.getD actor.toNat 0).toNat = (state.getD actor.toNat 0).toNat + amount.toNat ∧
        ∀ k, k ≠ actor.toNat → out.getD k 0 = state.getD k 0) := by
  have hsz := size_toUInt32 state hsmall
  unfold gcounter_inc
  by_cases hactor : actor.toNat < state.size
  · have hc : decide (actor ≥ state.size.toUInt32) = false := by
      apply decide_eq_false; show ¬ state.size.toUInt32 ≤ actor
      rw [UInt32.le_iff_toNat_le, hsz]; omega
    have hmax : U64_MAX.toNat = 2 ^ 64 - 1 := by decide
    have hword := (state.getD actor.toNat 0).toNat_lt
    have hamount := amount.toNat_lt
    have hsub : (U64_MAX - state.getD actor.toNat 0).toNat = 2 ^ 64 - 1 - (state.getD actor.toNat 0).toNat := by
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hmax]; omega), hmax]
    by_cases hover : (state.getD actor.toNat 0).toNat + amount.toNat < 2 ^ 64
    · right; right
      have hc2 : decide (amount > U64_MAX - state.getD actor.toNat 0) = false := by
        apply decide_eq_false; show ¬ U64_MAX - state.getD actor.toNat 0 < amount
        rw [UInt64.lt_iff_toNat_lt, hsub]; omega
      refine ⟨hactor, hover, state.setIfInBounds actor.toNat (state.getD actor.toNat 0 + amount), ?_,
        Array.size_setIfInBounds, ?_, ?_⟩
      · simp [-Array.getD_eq_getD_getElem?, hc, hc2]
      · rw [getD_setIfInBounds, if_pos ⟨rfl, hactor⟩, UInt64.toNat_add]
        exact Nat.mod_eq_of_lt hover
      · intro k hk
        rw [getD_setIfInBounds, if_neg (by omega)]
    · right; left
      have hc2 : decide (amount > U64_MAX - state.getD actor.toNat 0) = true := by
        apply decide_eq_true; show U64_MAX - state.getD actor.toNat 0 < amount
        rw [UInt64.lt_iff_toNat_lt, hsub]; omega
      refine ⟨hactor, by omega, ?_⟩
      simp [-Array.getD_eq_getD_getElem?, hc, hc2]
  · left
    have hc : decide (actor ≥ state.size.toUInt32) = true := by
      apply decide_eq_true; show state.size.toUInt32 ≤ actor
      rw [UInt32.le_iff_toNat_le, hsz]; omega
    refine ⟨by omega, ?_⟩
    simp [hc]

/-- A successful increment is inflationary in the pointwise order. -/
theorem gcounter_inc_inflationary (state out : Array UInt64) (actor : UInt32) (amount value : UInt64)
    (fuel : Nat) (hsmall : state.size < 2 ^ 32)
    (h : gcounter_inc state actor amount fuel = some (.Ok value, out)) :
    ∀ k, state.getD k 0 ≤ out.getD k 0 := by
  rcases gcounter_inc_spec state actor amount fuel hsmall with ⟨_, he⟩ | ⟨_, _, he⟩ | ⟨_, _, out', he, _, hword, hrest⟩
  · rw [he] at h; cases h
  · rw [he] at h; cases h
  · rw [he] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    intro k
    by_cases hk : k = actor.toNat
    · subst hk; rw [UInt64.le_iff_toNat_le, hword]; omega
    · rw [hrest k hk]; exact UInt64.le_iff_toNat_le.mpr (Nat.le_refl _)

/-! ## Value -/

/-- The exact sum of the first `k` words. -/
def prefixSum (a : Array UInt64) : Nat → Nat
  | 0 => 0
  | k + 1 => prefixSum a k + (a.getD k 0).toNat

/-- The sum loop: the running total is the saturated sum of the words
visited. -/
theorem vv_sum_loop_spec (state : Array UInt64) (fuel : Nat) : ∀ (total : UInt64) (i : UInt32),
    state.size < 2 ^ 32 → i.toNat ≤ state.size → state.size - i.toNat < fuel →
    total.toNat = min (prefixSum state i.toNat) (2 ^ 64 - 1) →
    ∃ total' i', vv_sum.loop1 state total i fuel = some (total', i') ∧
      total'.toNat = min (prefixSum state state.size) (2 ^ 64 - 1) := by
  induction fuel with
  | zero => intro total i _ _ hf _; omega
  | succ fuel ih =>
    intro total i hsmall hi hf htotal
    unfold vv_sum.loop1
    have hsz := size_toUInt32 state hsmall
    by_cases hlt : i.toNat < state.size
    · have hc : decide (i < state.size.toUInt32) = true := by
        apply decide_eq_true; rw [UInt32.lt_iff_toNat_lt, hsz]; exact hlt
      simp only [hc, ↓reduceIte]
      have hi1 : (i + 1).toNat = i.toNat + 1 := by
        rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 by decide]
        exact Nat.mod_eq_of_lt (by omega)
      have hmax : U64_MAX.toNat = 2 ^ 64 - 1 := by decide
      have hword := (state.getD i.toNat 0).toNat_lt
      have hsub : (U64_MAX - total).toNat = 2 ^ 64 - 1 - total.toNat := by
        rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hmax]; omega), hmax]
      have hnext : (if decide (state.getD i.toNat 0 > U64_MAX - total) = true then U64_MAX
          else total + state.getD i.toNat 0).toNat = min (prefixSum state (i.toNat + 1)) (2 ^ 64 - 1) := by
        by_cases hover : 2 ^ 64 - 1 - total.toNat < (state.getD i.toNat 0).toNat
        · have hc2 : decide (state.getD i.toNat 0 > U64_MAX - total) = true := by
            apply decide_eq_true; show U64_MAX - total < state.getD i.toNat 0
            rw [UInt64.lt_iff_toNat_lt, hsub]; exact hover
          simp only [hc2, ↓reduceIte, hmax, prefixSum]; omega
        · have hc2 : decide (state.getD i.toNat 0 > U64_MAX - total) = false := by
            apply decide_eq_false; show ¬ U64_MAX - total < state.getD i.toNat 0
            rw [UInt64.lt_iff_toNat_lt, hsub]; exact hover
          simp only [hc2, Bool.false_eq_true, ↓reduceIte, prefixSum]
          rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega
      obtain ⟨total', i', heq, hres⟩ :=
        ih _ (i + 1) hsmall (by rw [hi1]; omega) (by rw [hi1]; omega) (by rw [hi1]; exact hnext)
      exact ⟨total', i', heq, hres⟩
    · have hc : decide (i < state.size.toUInt32) = false := by
        apply decide_eq_false; rw [UInt32.lt_iff_toNat_lt, hsz]; exact hlt
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      refine ⟨total, i, rfl, ?_⟩
      have : i.toNat = state.size := by omega
      rw [htotal, this]

/-- **The counter value is the sum of the per-actor contributions**,
saturated at `2^64 - 1`. -/
theorem vv_sum_spec (state : Array UInt64) (hsmall : state.size < 2 ^ 32) (fuel : Nat)
    (hf : state.size < fuel) :
    ∃ v, vv_sum state fuel = some v ∧ v.toNat = min (prefixSum state state.size) (2 ^ 64 - 1) := by
  obtain ⟨total', i', heq, hres⟩ :=
    vv_sum_loop_spec state fuel 0 0 hsmall (by simp) (by simpa using hf) (by simp [prefixSum])
  exact ⟨total', by unfold vv_sum; simp [heq], hres⟩

theorem gcounter_value_spec (state : Array UInt64) (hsmall : state.size < 2 ^ 32) (fuel : Nat)
    (hf : state.size < fuel) :
    ∃ v, gcounter_value state fuel = some v ∧ v.toNat = min (prefixSum state state.size) (2 ^ 64 - 1) := by
  obtain ⟨v, hv, hres⟩ := vv_sum_spec state hsmall fuel hf
  exact ⟨v, by unfold gcounter_value; simp [hv], hres⟩

/-- The exact sum is monotone in the pointwise order, so the saturating
value is too: a query never decreases as a counter is merged. -/
theorem prefixSum_mono (a b : Array UInt64) (h : ∀ k, a.getD k 0 ≤ b.getD k 0) (n : Nat) :
    prefixSum a n ≤ prefixSum b n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have := UInt64.le_iff_toNat_le.mp (h n)
    simp only [prefixSum]; omega

theorem value_mono (a b : Array UInt64) (h : ∀ k, a.getD k 0 ≤ b.getD k 0) (n : Nat) :
    min (prefixSum a n) (2 ^ 64 - 1) ≤ min (prefixSum b n) (2 ^ 64 - 1) := by
  have := prefixSum_mono a b h n
  omega

/-! ## Delta -/

/-- The delta of an increment: the state whose only nonzero word is the
actor's (Almeida, Shoker, Baquero 2018, figure 2a). -/
def singleton (n : Nat) (actor : Nat) (word : UInt64) : Array UInt64 :=
  Array.ofFn (n := n) fun k => if k.val = actor then word else 0

theorem singleton_getD (n actor : Nat) (word : UInt64) (k : Nat) (hk : k < n) :
    (singleton n actor word).getD k 0 = if k = actor then word else 0 := by
  rw [getD_eq_getElem _ k (by simp [singleton]; exact hk)]
  simp [singleton]

/-- **Applying a delta is merging the delta state**: `gcounter_apply_delta`
leaves the join of the state with the single-entry state. -/
theorem gcounter_apply_delta_spec (state : Array UInt64) (actor : UInt32) (word : UInt64) (fuel : Nat)
    (hsmall : state.size < 2 ^ 32) (hactor : actor.toNat < state.size) :
    gcounter_apply_delta state actor word fuel =
      some (.Ok (decide (state.getD actor.toNat 0 < word)),
        vvJoin state (singleton state.size actor.toNat word)) := by
  have hsz := size_toUInt32 state hsmall
  have hc : decide (actor ≥ state.size.toUInt32) = false := by
    apply decide_eq_false; show ¬ state.size.toUInt32 ≤ actor
    rw [UInt32.le_iff_toNat_le, hsz]; omega
  have hzero : ∀ x : UInt64, maxJoin x 0 = x := by
    intro x; apply UInt64.toNat_inj.mp; rw [maxJoin_toNat]; simp
  unfold gcounter_apply_delta causal_frontier_observe
  by_cases hlt : state.getD actor.toNat 0 < word
  · have hjoin : state.setIfInBounds actor.toNat word = vvJoin state (singleton state.size actor.toNat word) := by
      apply ext_getD (by rw [Array.size_setIfInBounds, vvJoin_size])
      intro k hk
      rw [Array.size_setIfInBounds] at hk
      rw [vvJoin_getD _ _ k hk, singleton_getD _ _ _ k hk, getD_setIfInBounds]
      by_cases hka : actor.toNat = k
      · subst hka
        rw [if_pos ⟨rfl, hactor⟩, if_pos rfl]
        unfold maxJoin; rw [if_pos hlt]
      · rw [if_neg (by omega), if_neg (by omega), hzero]
    simp [-Array.getD_eq_getD_getElem?, hc, hlt, hjoin]
  · have hjoin : state = vvJoin state (singleton state.size actor.toNat word) := by
      apply ext_getD (by rw [vvJoin_size])
      intro k hk
      rw [vvJoin_getD _ _ k hk, singleton_getD _ _ _ k hk]
      by_cases hka : k = actor.toNat
      · subst hka
        rw [if_pos rfl]
        unfold maxJoin; rw [if_neg hlt]
      · rw [if_neg hka, hzero]
    simp [-Array.getD_eq_getD_getElem?, hc, hlt, ← hjoin]

/-! ## PN-Counter value -/

/-- The value `pn_difference` computes. -/
def pnDiff (p n : UInt64) : Int64 :=
  if p ≥ n then (if p - n > I64_MAX_U64 then I64_MAX_U64.toInt64 else (p - n).toInt64)
  else (if n - p > I64_MAX_U64 then (I64_MAX_U64 + 1).toInt64 else (0 - (n - p)).toInt64)

theorem pn_difference_eq (p n : UInt64) (fuel : Nat) : pn_difference p n fuel = some (pnDiff p n) := by
  simp [pn_difference, pnDiff]

theorem toInt_toInt64 (x : UInt64) : x.toInt64.toInt = (x.toNat : Int).bmod (2 ^ 64) := by
  show x.toInt64.toBitVec.toInt = _
  rw [UInt64.toBitVec_toInt64, BitVec.toInt_eq_toNat_bmod]
  rfl

/-- **The PN-Counter value is `P - N` clamped to the `i64` range.** -/
theorem pnDiff_toInt (p n : UInt64) :
    (pnDiff p n).toInt = max (-(2 ^ 63)) (min (2 ^ 63 - 1) ((p.toNat : Int) - (n.toNat : Int))) := by
  have hp := p.toNat_lt
  have hn := n.toNat_lt
  have hmax : I64_MAX_U64.toNat = 2 ^ 63 - 1 := by decide
  unfold pnDiff
  by_cases hge : p ≥ n
  · have hle : n.toNat ≤ p.toNat := UInt64.le_iff_toNat_le.mp hge
    have hsub : (p - n).toNat = p.toNat - n.toNat := UInt64.toNat_sub_of_le _ _ hge
    rw [if_pos hge]
    by_cases hbig : p - n > I64_MAX_U64
    · have : 2 ^ 63 - 1 < p.toNat - n.toNat := by
        have := UInt64.lt_iff_toNat_lt.mp hbig; omega
      rw [if_pos hbig]
      have hv : I64_MAX_U64.toInt64.toInt = 2 ^ 63 - 1 := by decide
      rw [hv]; omega
    · have : p.toNat - n.toNat ≤ 2 ^ 63 - 1 := by
        have : ¬ I64_MAX_U64.toNat < (p - n).toNat := fun h => hbig (UInt64.lt_iff_toNat_lt.mpr h)
        omega
      rw [if_neg hbig, toInt_toInt64, hsub, Int.bmod_def]
      split <;> omega
  · have hlt : p.toNat < n.toNat := by
      have : ¬ n.toNat ≤ p.toNat := fun h => hge (UInt64.le_iff_toNat_le.mpr h)
      omega
    have hsub : (n - p).toNat = n.toNat - p.toNat :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
    rw [if_neg hge]
    by_cases hbig : n - p > I64_MAX_U64
    · have : 2 ^ 63 - 1 < n.toNat - p.toNat := by
        have := UInt64.lt_iff_toNat_lt.mp hbig; omega
      rw [if_pos hbig]
      have hv : (I64_MAX_U64 + 1).toInt64.toInt = -(2 ^ 63) := by decide
      rw [hv]; omega
    · have hsmall : n.toNat - p.toNat ≤ 2 ^ 63 - 1 := by
        have : ¬ I64_MAX_U64.toNat < (n - p).toNat := fun h => hbig (UInt64.lt_iff_toNat_lt.mpr h)
        omega
      rw [if_neg hbig, toInt_toInt64]
      have hneg : (0 - (n - p)).toNat = 2 ^ 64 - (n.toNat - p.toNat) := by
        rw [UInt64.toNat_sub, hsub]; simp; omega
      rw [hneg, Int.bmod_def]
      split <;> omega

end Oak.Stdlib.Crdt
