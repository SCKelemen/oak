import Oak.Stdlib.IntrusiveExtracted

/-!
# Oak.Stdlib.IntrusiveWheelPlace — where the timer wheel puts a deadline

The arithmetic of the hierarchical timer wheel of
`stdlib/intrusive_hash.oak`, for every `u64` tick and deadline.

Slots are numbered `0 .. 255`: slot `64 * l + j` is slot `j` of level `l`.

* `gap n k`: the number of ticks from tick `n` until slot `k` is next
  processed — expired, for level 0; cascaded, for the upper levels. Slot
  `k` is processed by the tick at `n` exactly when `gap n k = 0`
  (`gap0_iff` … `gap3_iff` state this as the digit tests `wheel_tick`
  makes).
* `slotIdx n d`: the slot `wheel_slot` returns for deadline `d` at tick
  `n` (`wheel_slot_spec`).
* `Placed n d k`: a timer with deadline `d` may sit in slot `k` at tick
  `n`. On level 0 either the deadline has passed and the slot is the one
  the next tick expires, or the slot is expired exactly at tick `d`. On an
  upper level the slot is cascaded at or before tick `d`, and not before
  tick `n`.

The facts the tick proof uses:

* `placed_slot`: `wheel_slot` always returns a slot the timer may sit in.
* `slot_quiet`: an upper-level slot `wheel_slot` returns at tick `n` is
  not cascaded by the tick at `n`.
* `placed_step`: a timer in a slot the tick at `n` does not process may
  sit in the same slot at tick `n + 1`. The `+ 1` does not wrap: such a
  timer has `n < d`.
* `placed_due`: a timer whose deadline has passed sits in a slot the tick
  at `n` processes.
* `placed_fire`: a timer in the level-0 slot the tick at `n` expires has
  `d ≤ n`.

The bit-vector facts are restated over the naturals (`x &&& 63` is
`x % 64`, a shift is a division or a multiplication) and closed by `omega`,
so the module adds no axiom.
-/

namespace Oak.Stdlib.Intrusive.TimerWheel

/-! ## Bit-vector facts -/

/-- Ticks until level-0 slot `j` is expired. -/
def g0 (n j : UInt64) : UInt64 := (j - n) &&& 63
/-- Ticks until level-1 slot `j` is cascaded. -/
def g1 (n j : UInt64) : UInt64 := ((j <<< 6) - n) &&& 4095
/-- Ticks until level-2 slot `j` is cascaded. -/
def g2 (n j : UInt64) : UInt64 := ((j <<< 12) - n) &&& 262143
/-- Ticks until level-3 slot `j` is cascaded. -/
def g3 (n j : UInt64) : UInt64 := ((j <<< 18) - n) &&& 16777215

theorem nand63 (x : Nat) : x &&& 63 = x % 64 := Nat.and_two_pow_sub_one_eq_mod x 6
theorem nand4095 (x : Nat) : x &&& 4095 = x % 4096 := Nat.and_two_pow_sub_one_eq_mod x 12
theorem nand262143 (x : Nat) : x &&& 262143 = x % 262144 := Nat.and_two_pow_sub_one_eq_mod x 18
theorem nand16777215 (x : Nat) : x &&& 16777215 = x % 16777216 :=
  Nat.and_two_pow_sub_one_eq_mod x 24

/-- Restate a goal and its hypotheses about `u64` comparisons, masks by
`64^k - 1`, shifts by constants, `+` and `-` over the naturals. -/
macro "u64_nat" : tactic => `(tactic| (
  simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj, ne_eq,
    UInt64.toNat_and, UInt64.toNat_sub, UInt64.toNat_add, UInt64.toNat_shiftLeft,
    UInt64.toNat_shiftRight, UInt64.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    nand63, nand4095, nand262143, nand16777215, Nat.reduceMod, Nat.reducePow, Nat.reduceMul]
    at *))

theorem a0a (n : UInt64) : g0 n (n &&& 63) = 0 := by
  unfold g0
  have := n.toNat_lt
  u64_nat
  omega

theorem a0b (n d : UInt64) (h1 : ¬ d ≤ n) (h2 : d - n < 64) :
    n ≤ d ∧ d - n = g0 n (d &&& 63) := by
  unfold g0
  have := n.toNat_lt
  have := d.toNat_lt
  u64_nat
  omega

theorem a1 (n d : UInt64) (h1 : ¬ d ≤ n) (h2 : ¬ d - n < 64) (h3 : d - n < 4096) :
    n ≤ d ∧ g1 n ((d >>> 6) &&& 63) ≤ d - n ∧ g1 n ((d >>> 6) &&& 63) ≠ 0 := by
  unfold g1
  have := n.toNat_lt
  have := d.toNat_lt
  u64_nat
  omega

theorem a2 (n d : UInt64) (h1 : ¬ d ≤ n) (h2 : ¬ d - n < 4096) (h3 : d - n < 262144) :
    n ≤ d ∧ g2 n ((d >>> 12) &&& 63) ≤ d - n ∧ g2 n ((d >>> 12) &&& 63) ≠ 0 := by
  unfold g2
  have := n.toNat_lt
  have := d.toNat_lt
  u64_nat
  omega

/-- The farthest level, including the clamp of a deadline `64^4` ticks or
more ahead: `n + 16777215` does not wrap when it is used, the slot it
names is cascaded strictly before the deadline, and not at tick `n`. -/
theorem a3 (n d : UInt64) (h1 : ¬ d ≤ n) (h2 : ¬ d - n < 262144) :
    n ≤ d ∧
      g3 n (((if d - n < 16777216 then d else n + 16777215) >>> 18) &&& 63) ≤ d - n ∧
      g3 n (((if d - n < 16777216 then d else n + 16777215) >>> 18) &&& 63) ≠ 0 := by
  unfold g3
  have := n.toNat_lt
  have := d.toNat_lt
  split <;> (u64_nat; omega)

theorem b0 (n d j : UInt64) (h : (d ≤ n ∧ g0 n j = 0) ∨ (n ≤ d ∧ d - n = g0 n j))
    (hg : g0 n j ≠ 0) : n + 1 ≤ d ∧ d - (n + 1) = g0 (n + 1) j := by
  unfold g0 at *
  have := n.toNat_lt
  have := d.toNat_lt
  have := j.toNat_lt
  u64_nat
  omega

theorem b1 (n d j : UInt64) (h : n ≤ d) (h2 : g1 n j ≤ d - n) (hg : g1 n j ≠ 0) :
    n + 1 ≤ d ∧ g1 (n + 1) j ≤ d - (n + 1) := by
  unfold g1 at *
  have := n.toNat_lt
  have := d.toNat_lt
  have := j.toNat_lt
  u64_nat
  omega

theorem b2 (n d j : UInt64) (h : n ≤ d) (h2 : g2 n j ≤ d - n) (hg : g2 n j ≠ 0) :
    n + 1 ≤ d ∧ g2 (n + 1) j ≤ d - (n + 1) := by
  unfold g2 at *
  have := n.toNat_lt
  have := d.toNat_lt
  have := j.toNat_lt
  u64_nat
  omega

theorem b3 (n d j : UInt64) (h : n ≤ d) (h2 : g3 n j ≤ d - n) (hg : g3 n j ≠ 0) :
    n + 1 ≤ d ∧ g3 (n + 1) j ≤ d - (n + 1) := by
  unfold g3 at *
  have := n.toNat_lt
  have := d.toNat_lt
  have := j.toNat_lt
  u64_nat
  omega

theorem t0 (n j : UInt64) (hj : j < 64) : g0 n j = 0 ↔ j = n &&& 63 := by
  unfold g0
  have := n.toNat_lt
  u64_nat
  omega

theorem t1 (n j : UInt64) (hj : j < 64) :
    g1 n j = 0 ↔ (n &&& 63 = 0 ∧ j = (n >>> 6) &&& 63) := by
  unfold g1
  have := n.toNat_lt
  u64_nat
  omega

theorem t2 (n j : UInt64) (hj : j < 64) :
    g2 n j = 0 ↔ (n &&& 63 = 0 ∧ (n >>> 6) &&& 63 = 0 ∧ j = (n >>> 12) &&& 63) := by
  unfold g2
  have := n.toNat_lt
  u64_nat
  omega

theorem t3 (n j : UInt64) (hj : j < 64) :
    g3 n j = 0 ↔
      (n &&& 63 = 0 ∧ (n >>> 6) &&& 63 = 0 ∧ (n >>> 12) &&& 63 = 0 ∧ j = (n >>> 18) &&& 63) := by
  unfold g3
  have := n.toNat_lt
  u64_nat
  omega

theorem e0 (n d j : UInt64) (h : (d ≤ n ∧ g0 n j = 0) ∨ (n ≤ d ∧ d - n = g0 n j))
    (hd : d ≤ n) : g0 n j = 0 := by
  unfold g0 at *
  have := n.toNat_lt
  have := d.toNat_lt
  have := j.toNat_lt
  u64_nat
  omega

theorem e1 (n d g : UInt64) (h : n ≤ d) (h2 : g ≤ d - n) (hd : d ≤ n) : g = 0 := by
  have := n.toNat_lt
  have := d.toNat_lt
  u64_nat
  omega

theorem d0 (n d j : UInt64) (h : (d ≤ n ∧ g0 n j = 0) ∨ (n ≤ d ∧ d - n = g0 n j))
    (hg : g0 n j = 0) : d ≤ n := by
  unfold g0 at *
  have := n.toNat_lt
  have := d.toNat_lt
  have := j.toNat_lt
  u64_nat
  omega

/-- A digit is below 64. -/
theorem and63_lt (y : UInt64) : (y &&& 63) < 64 := by
  u64_nat
  omega

theorem and63_toNat_lt (y : UInt64) : (y &&& 63).toNat < 64 :=
  UInt64.lt_iff_toNat_lt.mp (and63_lt y)

/-- The `u32` digit test of `wheel_tick` is the `u64` one. -/
theorem trunc_eq_zero (y : UInt64) : ((y &&& 63).toUInt32 == 0) = true ↔ y &&& 63 = 0 := by
  constructor
  · intro h
    have h' : (y &&& 63).toUInt32 = 0 := by simpa using h
    have h2 := congrArg UInt32.toNat h'
    rw [UInt64.toNat_toUInt32] at h2
    have hlt := and63_toNat_lt y
    have z : (0 : UInt32).toNat = 0 := rfl
    have z' : (0 : UInt64).toNat = 0 := rfl
    apply UInt64.toNat_inj.mp
    rw [z] at h2
    rw [z']
    omega
  · intro h
    rw [h]
    rfl

/-! ## Slots as numbers -/

/-- The digit of slot `k` within its level. -/
def dig (k : Nat) : UInt64 := UInt64.ofNat (k % 64)

theorem dig_toNat (k : Nat) : (dig k).toNat = k % 64 := by
  unfold dig
  rw [UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by omega)

theorem dig_lt (k : Nat) : dig k < 64 := by
  rw [UInt64.lt_iff_toNat_lt, dig_toNat]
  exact Nat.mod_lt _ (by omega)

/-- The digit of a slot written as level base plus digit. -/
theorem dig_add (b : Nat) (x : UInt64) (hb : b % 64 = 0) (hx : x.toNat < 64) :
    dig (b + x.toNat) = x := by
  apply UInt64.toNat_inj.mp
  rw [dig_toNat]
  omega

/-- A slot of a level, from its digit. -/
theorem eq_of_dig {k b : Nat} {x : UInt64} (hb : b % 64 = 0) (hk1 : b ≤ k) (hk2 : k < b + 64)
    (hx : x.toNat < 64) : dig k = x ↔ k = b + x.toNat := by
  constructor
  · intro h
    have := dig_toNat k
    rw [h] at this
    omega
  · intro h
    rw [h]
    exact dig_add b x hb hx

/-- Ticks from tick `n` until slot `k` is next expired (level 0) or
cascaded (upper levels). -/
def gap (n : UInt64) (k : Nat) : UInt64 :=
  if k < 64 then g0 n (dig k) else if k < 128 then g1 n (dig k)
  else if k < 192 then g2 n (dig k) else g3 n (dig k)

/-- A timer with deadline `d` may sit in slot `k` at tick `n`. -/
def Placed (n d : UInt64) (k : Nat) : Prop :=
  if k < 64 then (d ≤ n ∧ gap n k = 0) ∨ (n ≤ d ∧ d - n = gap n k)
  else n ≤ d ∧ gap n k ≤ d - n

/-- The slot `wheel_slot` returns for deadline `d` at tick `n`. -/
def slotIdx (n d : UInt64) : Nat :=
  if d ≤ n then (n &&& 63).toNat
  else if d - n < 64 then (d &&& 63).toNat
  else if d - n < 4096 then 64 + ((d >>> 6) &&& 63).toNat
  else if d - n < 262144 then 128 + ((d >>> 12) &&& 63).toNat
  else 192 + (((if d - n < 16777216 then d else n + 16777215) >>> 18) &&& 63).toNat

theorem slot_lt (n d : UInt64) : slotIdx n d < 256 := by
  unfold slotIdx
  generalize (if d - n < 16777216 then d else n + 16777215) = far
  have h1 := and63_toNat_lt n
  have h2 := and63_toNat_lt d
  have h3 := and63_toNat_lt (d >>> 6)
  have h4 := and63_toNat_lt (d >>> 12)
  have h5 := and63_toNat_lt (far >>> 18)
  repeat' split
  all_goals omega

/-- A deadline at or before the current tick goes to the slot the next
tick expires. -/
theorem slot_past {n d : UInt64} (h : d ≤ n) : slotIdx n d = (n &&& 63).toNat := by
  unfold slotIdx
  rw [if_pos h]

theorem gap_low {n : UInt64} {k : Nat} (h : k < 64) : gap n k = g0 n (dig k) := by
  unfold gap
  rw [if_pos h]

theorem gap_l1 {n : UInt64} {k : Nat} (h1 : 64 ≤ k) (h2 : k < 128) : gap n k = g1 n (dig k) := by
  unfold gap
  rw [if_neg (by omega), if_pos h2]

theorem gap_l2 {n : UInt64} {k : Nat} (h1 : 128 ≤ k) (h2 : k < 192) : gap n k = g2 n (dig k) := by
  unfold gap
  rw [if_neg (by omega), if_neg (by omega), if_pos h2]

theorem gap_l3 {n : UInt64} {k : Nat} (h1 : 192 ≤ k) : gap n k = g3 n (dig k) := by
  unfold gap
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-- `wheel_slot` returns a slot the timer may sit in; an upper-level slot
it returns is not cascaded by the tick at `n`. -/
theorem placed_slot_quiet (n d : UInt64) :
    Placed n d (slotIdx n d) ∧ (64 ≤ slotIdx n d → gap n (slotIdx n d) ≠ 0) := by
  unfold slotIdx
  by_cases c0 : d ≤ n
  · rw [if_pos c0]
    have hlt := and63_toNat_lt n
    have hd : dig (n &&& 63).toNat = n &&& 63 := by simpa using dig_add 0 (n &&& 63) rfl hlt
    refine ⟨?_, fun h => by omega⟩
    unfold Placed
    rw [if_pos hlt, gap_low hlt, hd]
    exact Or.inl ⟨c0, a0a n⟩
  · rw [if_neg c0]
    by_cases c1 : d - n < 64
    · rw [if_pos c1]
      have hlt := and63_toNat_lt d
      have hd : dig (d &&& 63).toNat = d &&& 63 := by simpa using dig_add 0 (d &&& 63) rfl hlt
      refine ⟨?_, fun h => by omega⟩
      unfold Placed
      rw [if_pos hlt, gap_low hlt, hd]
      exact Or.inr (a0b n d c0 c1)
    · rw [if_neg c1]
      by_cases c2 : d - n < 4096
      · rw [if_pos c2]
        have hlt := and63_toNat_lt (d >>> 6)
        have hd := dig_add 64 ((d >>> 6) &&& 63) rfl hlt
        have ha := a1 n d c0 c1 c2
        have hg : gap n (64 + ((d >>> 6) &&& 63).toNat) = g1 n ((d >>> 6) &&& 63) := by
          rw [gap_l1 (by omega) (by omega), hd]
        unfold Placed
        rw [if_neg (by omega), hg]
        exact ⟨⟨ha.1, ha.2.1⟩, fun _ => ha.2.2⟩
      · rw [if_neg c2]
        by_cases c3 : d - n < 262144
        · rw [if_pos c3]
          have hlt := and63_toNat_lt (d >>> 12)
          have hd := dig_add 128 ((d >>> 12) &&& 63) rfl hlt
          have ha := a2 n d c0 c2 c3
          have hg : gap n (128 + ((d >>> 12) &&& 63).toNat) = g2 n ((d >>> 12) &&& 63) := by
            rw [gap_l2 (by omega) (by omega), hd]
          unfold Placed
          rw [if_neg (by omega), hg]
          exact ⟨⟨ha.1, ha.2.1⟩, fun _ => ha.2.2⟩
        · rw [if_neg c3]
          have hlt := and63_toNat_lt ((if d - n < 16777216 then d else n + 16777215) >>> 18)
          have hd := dig_add 192 (((if d - n < 16777216 then d else n + 16777215) >>> 18) &&& 63)
            rfl hlt
          have ha := a3 n d c0 c3
          have hg : gap n (192 +
              (((if d - n < 16777216 then d else n + 16777215) >>> 18) &&& 63).toNat) =
              g3 n (((if d - n < 16777216 then d else n + 16777215) >>> 18) &&& 63) := by
            rw [gap_l3 (by omega), hd]
          unfold Placed
          rw [if_neg (by omega), hg]
          exact ⟨⟨ha.1, ha.2.1⟩, fun _ => ha.2.2⟩

theorem placed_slot (n d : UInt64) : Placed n d (slotIdx n d) := (placed_slot_quiet n d).1

theorem slot_quiet (n d : UInt64) (h : 64 ≤ slotIdx n d) : gap n (slotIdx n d) ≠ 0 :=
  (placed_slot_quiet n d).2 h

/-- A timer in a slot the tick at `n` does not process may sit in the same
slot at tick `n + 1`. -/
theorem placed_step {n d : UInt64} {k : Nat} (h : Placed n d k) (hg : gap n k ≠ 0) :
    Placed (n + 1) d k := by
  unfold Placed at h ⊢
  by_cases c0 : k < 64
  · rw [if_pos c0] at h ⊢
    rw [gap_low c0] at h hg ⊢
    exact Or.inr (b0 n d (dig k) h hg)
  · rw [if_neg c0] at h ⊢
    by_cases c1 : k < 128
    · rw [gap_l1 (by omega) c1] at h hg ⊢
      exact b1 n d (dig k) h.1 h.2 hg
    · by_cases c2 : k < 192
      · rw [gap_l2 (by omega) c2] at h hg ⊢
        exact b2 n d (dig k) h.1 h.2 hg
      · rw [gap_l3 (by omega)] at h hg ⊢
        exact b3 n d (dig k) h.1 h.2 hg

/-- A timer in a slot the tick at `n` does not process has a later
deadline. -/
theorem placed_due {n d : UInt64} {k : Nat} (h : Placed n d k) (hd : d ≤ n) : gap n k = 0 := by
  unfold Placed at h
  by_cases c0 : k < 64
  · rw [if_pos c0] at h
    rw [gap_low c0] at h ⊢
    exact e0 n d (dig k) h hd
  · rw [if_neg c0] at h
    exact e1 n d _ h.1 h.2 hd

/-- A timer in the level-0 slot the tick at `n` expires is due. -/
theorem placed_fire {n d : UInt64} {k : Nat} (hk : k < 64) (h : Placed n d k)
    (hg : gap n k = 0) : d ≤ n := by
  unfold Placed at h
  rw [if_pos hk] at h
  rw [gap_low hk] at h hg
  exact d0 n d (dig k) h hg

/-- The level-0 slot the tick at `n` expires is `n mod 64`. -/
theorem gap0_iff (n : UInt64) {k : Nat} (hk : k < 64) :
    gap n k = 0 ↔ k = (n &&& 63).toNat := by
  rw [gap_low hk, t0 n (dig k) (dig_lt k)]
  simpa using eq_of_dig (b := 0) (k := k) (x := n &&& 63) rfl (by omega) (by omega)
    (and63_toNat_lt n)

/-- The level-1 slot the tick at `n` cascades. -/
theorem gap1_iff (n : UInt64) {k : Nat} (h1 : 64 ≤ k) (h2 : k < 128) :
    gap n k = 0 ↔ (n &&& 63 = 0 ∧ k = 64 + ((n >>> 6) &&& 63).toNat) := by
  rw [gap_l1 h1 h2, t1 n (dig k) (dig_lt k),
    eq_of_dig (b := 64) rfl h1 (by omega) (and63_toNat_lt _)]

/-- The level-2 slot the tick at `n` cascades. -/
theorem gap2_iff (n : UInt64) {k : Nat} (h1 : 128 ≤ k) (h2 : k < 192) :
    gap n k = 0 ↔
      (n &&& 63 = 0 ∧ (n >>> 6) &&& 63 = 0 ∧ k = 128 + ((n >>> 12) &&& 63).toNat) := by
  rw [gap_l2 h1 h2, t2 n (dig k) (dig_lt k),
    eq_of_dig (b := 128) rfl h1 (by omega) (and63_toNat_lt _)]

/-- The level-3 slot the tick at `n` cascades. -/
theorem gap3_iff (n : UInt64) {k : Nat} (h1 : 192 ≤ k) (h2 : k < 256) :
    gap n k = 0 ↔
      (n &&& 63 = 0 ∧ (n >>> 6) &&& 63 = 0 ∧ (n >>> 12) &&& 63 = 0 ∧
        k = 192 + ((n >>> 18) &&& 63).toNat) := by
  rw [gap_l3 h1, t3 n (dig k) (dig_lt k),
    eq_of_dig (b := 192) rfl h1 (by omega) (and63_toNat_lt _)]

/-! ## The extracted `wheel_slot` -/

theorem add_digit_toNat (b : UInt32) (o : Nat) (x : UInt64) (hx : x.toNat < 64) (ho : o ≤ 192)
    (hb : b.toNat + 257 ≤ 4294967296) (c : UInt32) (hc : c.toNat = b.toNat + o) :
    (c + x.toUInt32).toNat = b.toNat + (o + x.toNat) := by
  have h1 : x.toUInt32.toNat = x.toNat := by
    rw [UInt64.toNat_toUInt32]
    exact Nat.mod_eq_of_lt (by omega)
  rw [UInt32.toNat_add, h1, hc]
  have : b.toNat + o + x.toNat < 4294967296 := by omega
  rw [show (2 : Nat) ^ 32 = 4294967296 from rfl, Nat.mod_eq_of_lt this]
  omega

theorem add_const_toNat (b : UInt32) (o : UInt32) (hb : b.toNat + o.toNat < 4294967296) :
    (b + o).toNat = b.toNat + o.toNat := by
  rw [UInt32.toNat_add]
  exact Nat.mod_eq_of_lt hb

/-- **`wheel_slot` returns the sentinel of slot `slotIdx now d`.** -/
theorem wheel_slot_spec (base : UInt32) (now d : UInt64) (fuel : Nat)
    (hb : base.toNat + 257 ≤ 4294967296) :
    ∃ r, wheel_slot base now d fuel = some r ∧ r.toNat = base.toNat + slotIdx now d := by
  have z64 : (64 : UInt32).toNat = 64 := rfl
  have z128 : (128 : UInt32).toNat = 128 := rfl
  have z192 : (192 : UInt32).toNat = 192 := rfl
  unfold wheel_slot slotIdx
  by_cases c0 : d ≤ now
  · refine ⟨base + (now &&& 63).toUInt32, by simp [c0], ?_⟩
    rw [if_pos c0]
    simpa using add_digit_toNat base 0 (now &&& 63) (and63_toNat_lt _) (by omega) hb base rfl
  · by_cases c1 : d - now < 64
    · refine ⟨base + (d &&& 63).toUInt32, by simp [c0, c1], ?_⟩
      rw [if_neg c0, if_pos c1]
      simpa using add_digit_toNat base 0 (d &&& 63) (and63_toNat_lt _) (by omega) hb base rfl
    · by_cases c2 : d - now < 4096
      · refine ⟨base + (64 : UInt32) + ((d >>> 6) &&& 63).toUInt32, by simp [c0, c1, c2], ?_⟩
        rw [if_neg c0, if_neg c1, if_pos c2]
        exact add_digit_toNat base 64 _ (and63_toNat_lt _) (by omega) hb _
          (add_const_toNat base 64 (by rw [z64]; omega))
      · by_cases c3 : d - now < 262144
        · refine ⟨base + (128 : UInt32) + ((d >>> 12) &&& 63).toUInt32, by simp [c0, c1, c2, c3], ?_⟩
          rw [if_neg c0, if_neg c1, if_neg c2, if_pos c3]
          exact add_digit_toNat base 128 _ (and63_toNat_lt _) (by omega) hb _
            (add_const_toNat base 128 (by rw [z128]; omega))
        · refine ⟨base + (192 : UInt32) +
            (((if d - now < 16777216 then d else now + 16777215) >>> 18) &&& 63).toUInt32,
            by simp [c0, c1, c2, c3], ?_⟩
          rw [if_neg c0, if_neg c1, if_neg c2, if_neg c3]
          exact add_digit_toNat base 192 _ (and63_toNat_lt _) (by omega) hb _
            (add_const_toNat base 192 (by rw [z192]; omega))

end Oak.Stdlib.Intrusive.TimerWheel
