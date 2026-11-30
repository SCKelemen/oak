import Oak.Stdlib.IntrusiveWheelPlace
import Oak.Stdlib.IntrusiveWheelSlots

/-!
# Oak.Stdlib.IntrusiveWheelModel — one tick of the timer wheel, on sequences

The abstract side of `wheel_tick` of `stdlib/intrusive_hash.oak`. A wheel
is a family `S : Nat → List Nat` of slot sequences (slot `64 * l + j` is
slot `j` of level `l`; index 256 is the scratch list) and a deadline for
each timer, `Dl : Nat → UInt64`.

* `casc n Dl S k`: `wheel_cascade` of slot `k` at tick `n` — the timers of
  slot `k` are appended, in order, to the slots `wheel_slot` names.
* `phase n Dl S`: the cascades `wheel_tick` makes at tick `n`, in its
  order (level 1, then level 2, then level 3).
* `tickM n Dl S`: the wheel after the tick; `phase n Dl S (idx n)` is the
  sequence the tick expires.
* `Good n Dl S`: every timer sits in a slot it may sit in at tick `n`
  (`Placed`). `Armed S t`: timer `t` is in some slot.

For a `Good` wheel, with no further hypothesis (in particular none on `n`:
the tick at `2^64 - 1` expires every timer):

* `fired_iff`: the tick at `n` expires exactly the armed timers with
  deadline `≤ n`.
* `rest_iff`: exactly the armed timers with deadline `> n` stay armed.
* `tick_good`: the wheel after the tick is `Good` at `n + 1`.
* `phase_order`: the expired sequence is the level-0 slot `n mod 64` in
  its order, followed by the due timers of the cascaded level-1 slot, then
  those of the level-2 slot, then those of the level-3 slot, each in slot
  order.
* `casc_self_nil` (with `slot_quiet`): no timer is placed back into the
  slot being cascaded.
-/

namespace Oak.Stdlib.Intrusive.TimerWheel

/-- `wheel_cascade` of slot `k` at tick `n`, on sequences. -/
def casc (n : UInt64) (Dl : Nat → UInt64) (S : Nat → List Nat) (k : Nat) : Nat → List Nat :=
  fun j => if j = 256 then [] else
    (if j = k then [] else S j) ++ (S k).filter (fun t => decide (slotIdx n (Dl t) = j))

/-- The level-0 slot the tick at `n` expires. -/
def idx (n : UInt64) : Nat := (n &&& 63).toNat
/-- The level-1 slot the tick at `n` cascades when `n mod 64 = 0`. -/
def k1 (n : UInt64) : Nat := 64 + ((n >>> 6) &&& 63).toNat
/-- The level-2 slot the tick at `n` cascades when `n mod 64^2 = 0`. -/
def k2 (n : UInt64) : Nat := 128 + ((n >>> 12) &&& 63).toNat
/-- The level-3 slot the tick at `n` cascades when `n mod 64^3 = 0`. -/
def k3 (n : UInt64) : Nat := 192 + ((n >>> 18) &&& 63).toNat

theorem idx_lt (n : UInt64) : idx n < 64 := and63_toNat_lt n
theorem k1_bounds (n : UInt64) : 64 ≤ k1 n ∧ k1 n < 128 := by
  have := and63_toNat_lt (n >>> 6)
  unfold k1
  omega
theorem k2_bounds (n : UInt64) : 128 ≤ k2 n ∧ k2 n < 192 := by
  have := and63_toNat_lt (n >>> 12)
  unfold k2
  omega
theorem k3_bounds (n : UInt64) : 192 ≤ k3 n ∧ k3 n < 256 := by
  have := and63_toNat_lt (n >>> 18)
  unfold k3
  omega

/-- The cascades of the tick at `n`. -/
def phase (n : UInt64) (Dl : Nat → UInt64) (S : Nat → List Nat) : Nat → List Nat :=
  if n &&& 63 = 0 then
    (if (n >>> 6) &&& 63 = 0 then
      (if (n >>> 12) &&& 63 = 0 then
        casc n Dl (casc n Dl (casc n Dl S (k1 n)) (k2 n)) (k3 n)
      else casc n Dl (casc n Dl S (k1 n)) (k2 n))
    else casc n Dl S (k1 n))
  else S

/-- The wheel after the tick at `n`. -/
def tickM (n : UInt64) (Dl : Nat → UInt64) (S : Nat → List Nat) : Nat → List Nat :=
  upd (phase n Dl S) (idx n) []

/-- Every timer sits in a slot it may sit in at tick `n`. -/
def Good (n : UInt64) (Dl : Nat → UInt64) (S : Nat → List Nat) : Prop :=
  ∀ k, k < 256 → ∀ t, t ∈ S k → Placed n (Dl t) k

/-- Timer `t` is armed: it is in one of the 256 slots. -/
def Armed (S : Nat → List Nat) (t : Nat) : Prop := ∃ k, k < 256 ∧ t ∈ S k

/-- The due timers of a sequence, in order. -/
def dueOf (n : UInt64) (Dl : Nat → UInt64) (l : List Nat) : List Nat :=
  l.filter (fun t => decide (Dl t ≤ n))

variable {n : UInt64} {Dl : Nat → UInt64} {S : Nat → List Nat}

theorem phase_cases {P : (Nat → List Nat) → Prop}
    (h0 : n &&& 63 ≠ 0 → P S)
    (h1 : n &&& 63 = 0 → (n >>> 6) &&& 63 ≠ 0 → P (casc n Dl S (k1 n)))
    (h2 : n &&& 63 = 0 → (n >>> 6) &&& 63 = 0 → (n >>> 12) &&& 63 ≠ 0 →
      P (casc n Dl (casc n Dl S (k1 n)) (k2 n)))
    (h3 : n &&& 63 = 0 → (n >>> 6) &&& 63 = 0 → (n >>> 12) &&& 63 = 0 →
      P (casc n Dl (casc n Dl (casc n Dl S (k1 n)) (k2 n)) (k3 n))) :
    P (phase n Dl S) := by
  unfold phase
  by_cases c0 : n &&& 63 = 0
  · rw [if_pos c0]
    by_cases c1 : (n >>> 6) &&& 63 = 0
    · rw [if_pos c1]
      by_cases c2 : (n >>> 12) &&& 63 = 0
      · rw [if_pos c2]
        exact h3 c0 c1 c2
      · rw [if_neg c2]
        exact h2 c0 c1 c2
    · rw [if_neg c1]
      exact h1 c0 c1
  · rw [if_neg c0]
    exact h0 c0

theorem mem_casc {k j t : Nat} (hj : j < 256) :
    t ∈ casc n Dl S k j ↔ (j ≠ k ∧ t ∈ S j) ∨ (t ∈ S k ∧ slotIdx n (Dl t) = j) := by
  unfold casc
  rw [if_neg (by omega)]
  by_cases c : j = k
  · subst c
    simp [List.mem_filter]
  · simp [c, List.mem_filter]

theorem casc_scratch (k : Nat) : casc n Dl S k 256 = [] := by
  simp [casc]

/-- A cascade leaves the lists beyond the wheel's alone. -/
theorem casc_out {k j : Nat} (hj : 256 < j) : casc n Dl S k j = (if j = k then [] else S j) := by
  unfold casc
  rw [if_neg (by omega)]
  have : (S k).filter (fun t => decide (slotIdx n (Dl t) = j)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro t _
    have := slot_lt n (Dl t)
    simp only [decide_eq_true_eq]
    omega
  rw [this, List.append_nil]

theorem casc_congr {T : Nat → List Nat} {m : Nat} (h : ∀ j, j < m → S j = T j) {k : Nat}
    (hk : k < m) (j : Nat) (hj : j < m) : casc n Dl S k j = casc n Dl T k j := by
  unfold casc
  rw [h j hj, h k hk]

theorem phase_congr {T : Nat → List Nat} {m : Nat} (hm : 256 ≤ m) (h : ∀ j, j < m → S j = T j)
    (j : Nat) (hj : j < m) : phase n Dl S j = phase n Dl T j := by
  have b1 := (k1_bounds n).2
  have b2 := (k2_bounds n).2
  have b3 := (k3_bounds n).2
  have e1 := casc_congr (n := n) (Dl := Dl) h (k := k1 n) (by omega)
  have e2 := casc_congr (n := n) (Dl := Dl) e1 (k := k2 n) (by omega)
  have e3 := casc_congr (n := n) (Dl := Dl) e2 (k := k3 n) (by omega)
  unfold phase
  repeat' split
  · exact e3 j hj
  · exact e2 j hj
  · exact e1 j hj
  · exact h j hj

theorem phase_out {j : Nat} (hj : 256 < j) : phase n Dl S j = S j := by
  have b1 := (k1_bounds n).2
  have b2 := (k2_bounds n).2
  have b3 := (k3_bounds n).2
  unfold phase
  repeat' split
  · rw [casc_out hj, if_neg (by omega), casc_out hj, if_neg (by omega), casc_out hj,
      if_neg (by omega)]
  · rw [casc_out hj, if_neg (by omega), casc_out hj, if_neg (by omega)]
  · rw [casc_out hj, if_neg (by omega)]
  · rfl

theorem phase_scratch (h : S 256 = []) : phase n Dl S 256 = [] := by
  unfold phase
  repeat' split
  · exact casc_scratch _
  · exact casc_scratch _
  · exact casc_scratch _
  · exact h

/-! ## Which timers a tick expires -/

/-- The slots the tick at `n` cascades are the ones `wheel_tick` names. -/
theorem active_upper {j : Nat} (h64 : 64 ≤ j) (hj : j < 256) (hz : gap n j = 0) :
    n &&& 63 = 0 ∧ (j = k1 n ∨ ((n >>> 6) &&& 63 = 0 ∧
      (j = k2 n ∨ ((n >>> 12) &&& 63 = 0 ∧ j = k3 n)))) := by
  by_cases c1 : j < 128
  · have := (gap1_iff n h64 c1).mp hz
    exact ⟨this.1, Or.inl this.2⟩
  · by_cases c2 : j < 192
    · have := (gap2_iff n (by omega) c2).mp hz
      exact ⟨this.1, Or.inr ⟨this.2.1, Or.inl this.2.2⟩⟩
    · have := (gap3_iff n (by omega) hj).mp hz
      exact ⟨this.1, Or.inr ⟨this.2.1, Or.inr ⟨this.2.2.1, this.2.2.2⟩⟩⟩

/-- The invariant of the cascade phase: every timer may sit where it is,
and an upper slot the tick cascades that still holds a timer is in `X`. -/
def Q (n : UInt64) (Dl : Nat → UInt64) (X : Nat → Prop) (S : Nat → List Nat) : Prop :=
  ∀ j, j < 256 → ∀ t, t ∈ S j → Placed n (Dl t) j ∧ (64 ≤ j → gap n j = 0 → X j)

theorem Q_casc {X : Nat → Prop} (h : Q n Dl X S) (k : Nat) :
    Q n Dl (fun j => X j ∧ j ≠ k) (casc n Dl S k) := by
  intro j hj t ht
  rcases (mem_casc hj).mp ht with ⟨c, a⟩ | ⟨_, e⟩
  · exact ⟨(h j hj t a).1, fun h1 h2 => ⟨(h j hj t a).2 h1 h2, c⟩⟩
  · subst e
    exact ⟨placed_slot n (Dl t), fun h1 h2 => absurd h2 (slot_quiet n (Dl t) h1)⟩

/-- After the cascades every timer may sit where it is, and no upper slot
the tick cascades holds a timer. -/
theorem phase_quiet (hg : Good n Dl S) :
    ∀ j, j < 256 → ∀ t, t ∈ phase n Dl S j → Placed n (Dl t) j ∧ (64 ≤ j → gap n j ≠ 0) := by
  have hQ : Q n Dl (fun _ => True) S := fun j hj t ht => ⟨hg j hj t ht, fun _ _ => trivial⟩
  refine phase_cases (P := fun T => ∀ j, j < 256 → ∀ t, t ∈ T j →
    Placed n (Dl t) j ∧ (64 ≤ j → gap n j ≠ 0)) ?_ ?_ ?_ ?_
  · intro c0 j hj t ht
    exact ⟨hg j hj t ht, fun h64 hz => c0 (active_upper h64 hj hz).1⟩
  · intro c0 c1 j hj t ht
    obtain ⟨hp, hx⟩ := Q_casc hQ (k1 n) j hj t ht
    refine ⟨hp, fun h64 hz => ?_⟩
    have hx' := hx h64 hz
    rcases (active_upper h64 hj hz).2 with e | ⟨e, _⟩
    · exact hx'.2 e
    · exact c1 e
  · intro c0 c1 c2 j hj t ht
    obtain ⟨hp, hx⟩ := Q_casc (Q_casc hQ (k1 n)) (k2 n) j hj t ht
    refine ⟨hp, fun h64 hz => ?_⟩
    have hx' := hx h64 hz
    rcases (active_upper h64 hj hz).2 with e | ⟨_, e | ⟨e, _⟩⟩
    · exact hx'.1.2 e
    · exact hx'.2 e
    · exact c2 e
  · intro c0 c1 c2 j hj t ht
    obtain ⟨hp, hx⟩ := Q_casc (Q_casc (Q_casc hQ (k1 n)) (k2 n)) (k3 n) j hj t ht
    refine ⟨hp, fun h64 hz => ?_⟩
    have hx' := hx h64 hz
    rcases (active_upper h64 hj hz).2 with e | ⟨_, e | ⟨_, e⟩⟩
    · exact hx'.1.1.2 e
    · exact hx'.1.2 e
    · exact hx'.2 e

/-- A cascade neither arms nor disarms a timer. -/
theorem armed_casc {k : Nat} (hk : k < 256) (t : Nat) :
    Armed (casc n Dl S k) t ↔ Armed S t := by
  constructor
  · rintro ⟨j, hj, ht⟩
    rcases (mem_casc hj).mp ht with ⟨_, a⟩ | ⟨a, _⟩
    · exact ⟨j, hj, a⟩
    · exact ⟨k, hk, a⟩
  · rintro ⟨j, hj, ht⟩
    by_cases c : j = k
    · subst c
      exact ⟨slotIdx n (Dl t), slot_lt _ _, (mem_casc (slot_lt _ _)).mpr (Or.inr ⟨ht, rfl⟩)⟩
    · exact ⟨j, hj, (mem_casc hj).mpr (Or.inl ⟨c, ht⟩)⟩

theorem armed_phase (t : Nat) : Armed (phase n Dl S) t ↔ Armed S t := by
  have b1 := (k1_bounds n).2
  have b2 := (k2_bounds n).2
  have b3 := (k3_bounds n).2
  refine phase_cases (P := fun T => Armed T t ↔ Armed S t) ?_ ?_ ?_ ?_
  · intro _
    exact Iff.rfl
  · intro _ _
    exact armed_casc (by omega) t
  · intro _ _ _
    exact (armed_casc (by omega) t).trans (armed_casc (by omega) t)
  · intro _ _ _
    exact (armed_casc (by omega) t).trans ((armed_casc (by omega) t).trans
      (armed_casc (by omega) t))

/-- **The tick at `n` expires exactly the armed timers with deadline at or
before `n`.** -/
theorem fired_iff (hg : Good n Dl S) (t : Nat) :
    t ∈ phase n Dl S (idx n) ↔ Armed S t ∧ Dl t ≤ n := by
  have hi := idx_lt n
  constructor
  · intro ht
    refine ⟨(armed_phase t).mp ⟨idx n, by omega, ht⟩, ?_⟩
    exact placed_fire hi (phase_quiet hg (idx n) (by omega) t ht).1 ((gap0_iff n hi).mpr rfl)
  · rintro ⟨ha, hd⟩
    obtain ⟨j, hj, ht⟩ := (armed_phase (n := n) (Dl := Dl) t).mpr ha
    obtain ⟨hp, hq⟩ := phase_quiet hg j hj t ht
    have hz := placed_due hp hd
    have hj64 : j < 64 := by
      by_cases c : j < 64
      · exact c
      · exact absurd hz (hq (by omega))
    have e : j = idx n := (gap0_iff n hj64).mp hz
    rw [← e]
    exact ht

/-- **Exactly the armed timers with a later deadline stay armed.** -/
theorem rest_iff (hg : Good n Dl S) (t : Nat) :
    Armed (tickM n Dl S) t ↔ Armed S t ∧ n < Dl t := by
  have hi := idx_lt n
  constructor
  · rintro ⟨j, hj, ht⟩
    unfold tickM upd at ht
    by_cases c : j = idx n
    · simp [c] at ht
    · rw [if_neg c] at ht
      refine ⟨(armed_phase t).mp ⟨j, hj, ht⟩, ?_⟩
      apply UInt64.not_le.mp
      intro hd
      obtain ⟨hp, hq⟩ := phase_quiet hg j hj t ht
      have hz := placed_due hp hd
      by_cases c64 : j < 64
      · exact c ((gap0_iff n c64).mp hz)
      · exact hq (by omega) hz
  · rintro ⟨ha, hd⟩
    obtain ⟨j, hj, ht⟩ := (armed_phase (n := n) (Dl := Dl) t).mpr ha
    have c : j ≠ idx n := by
      intro e
      rw [e] at ht
      exact UInt64.not_le.mpr hd ((fired_iff hg t).mp ht).2
    refine ⟨j, hj, ?_⟩
    unfold tickM upd
    rw [if_neg c]
    exact ht

/-- **The wheel after the tick at `n` is well placed at `n + 1`.** -/
theorem tick_good (hg : Good n Dl S) : Good (n + 1) Dl (tickM n Dl S) := by
  intro j hj t ht
  unfold tickM upd at ht
  by_cases c : j = idx n
  · simp [c] at ht
  · rw [if_neg c] at ht
    obtain ⟨hp, hq⟩ := phase_quiet hg j hj t ht
    apply placed_step hp
    by_cases c64 : j < 64
    · exact fun hz => c ((gap0_iff n c64).mp hz)
    · exact hq (by omega)

/-! ## The order of the expired sequence -/

/-- `wheel_slot` names the slot the tick at `n` expires exactly for a
deadline at or before `n`. -/
theorem slot_due_iff (n d : UInt64) : slotIdx n d = idx n ↔ d ≤ n := by
  constructor
  · intro h
    have hp := placed_slot n d
    rw [h] at hp
    exact placed_fire (idx_lt n) hp ((gap0_iff n (idx_lt n)).mpr rfl)
  · exact slot_past

/-- No deadline is placed into an upper slot the tick at `n` cascades. -/
theorem filter_quiet (l : List Nat) {k : Nat} (h64 : 64 ≤ k) (hz : gap n k = 0) :
    l.filter (fun t => decide (slotIdx n (Dl t) = k)) = [] := by
  rw [List.filter_eq_nil_iff]
  intro t _
  simp only [decide_eq_true_eq]
  intro e
  have := slot_quiet n (Dl t) (by rw [e]; exact h64)
  rw [e] at this
  exact this hz

/-- **No timer is placed back into the slot being cascaded**, when that
slot is one the tick cascades. -/
theorem casc_self_nil {k : Nat} (h64 : 64 ≤ k) (hk : k < 256) (hz : gap n k = 0) :
    casc n Dl S k k = [] := by
  unfold casc
  rw [if_neg (by omega), if_pos rfl, filter_quiet _ h64 hz]
  rfl

theorem casc_idx {k : Nat} (h64 : 64 ≤ k) :
    casc n Dl S k (idx n) = S (idx n) ++ dueOf n Dl (S k) := by
  have hi := idx_lt n
  unfold casc dueOf
  rw [if_neg (by omega), if_neg (by omega)]
  congr 1
  apply List.filter_congr
  intro t _
  exact decide_eq_decide.mpr (slot_due_iff n (Dl t))

theorem casc_keep {k j : Nat} (hjk : j ≠ k) (h64 : 64 ≤ j) (hj : j < 256) (hz : gap n j = 0) :
    casc n Dl S k j = S j := by
  unfold casc
  rw [if_neg (by omega), if_neg hjk, filter_quiet _ h64 hz, List.append_nil]

/-- **The order in which a tick expires timers.** The level-0 slot
`n mod 64` in its order, then the due timers of the level-1 slot the tick
cascades, then those of the level-2 slot, then those of the level-3 slot,
each in slot order. -/
theorem phase_order (n : UInt64) (Dl : Nat → UInt64) (S : Nat → List Nat) :
    phase n Dl S (idx n) = S (idx n)
      ++ (if n &&& 63 = 0 then dueOf n Dl (S (k1 n)) else [])
      ++ (if n &&& 63 = 0 ∧ (n >>> 6) &&& 63 = 0 then dueOf n Dl (S (k2 n)) else [])
      ++ (if n &&& 63 = 0 ∧ (n >>> 6) &&& 63 = 0 ∧ (n >>> 12) &&& 63 = 0 then
            dueOf n Dl (S (k3 n)) else []) := by
  have b1 := k1_bounds n
  have b2 := k2_bounds n
  have b3 := k3_bounds n
  refine phase_cases (P := fun T => T (idx n) = S (idx n)
      ++ (if n &&& 63 = 0 then dueOf n Dl (S (k1 n)) else [])
      ++ (if n &&& 63 = 0 ∧ (n >>> 6) &&& 63 = 0 then dueOf n Dl (S (k2 n)) else [])
      ++ (if n &&& 63 = 0 ∧ (n >>> 6) &&& 63 = 0 ∧ (n >>> 12) &&& 63 = 0 then
            dueOf n Dl (S (k3 n)) else [])) ?_ ?_ ?_ ?_
  · intro c0
    show S (idx n) = _
    rw [if_neg c0, if_neg (fun h => c0 h.1), if_neg (fun h => c0 h.1)]
    simp
  · intro c0 c1
    show casc n Dl S (k1 n) (idx n) = _
    rw [if_pos c0, if_neg (fun h => c1 h.2), if_neg (fun h => c1 h.2.1), casc_idx b1.1]
    simp
  · intro c0 c1 c2
    show casc n Dl (casc n Dl S (k1 n)) (k2 n) (idx n) = _
    have z2 : gap n (k2 n) = 0 := (gap2_iff n b2.1 b2.2).mpr ⟨c0, c1, rfl⟩
    rw [if_pos c0, if_pos ⟨c0, c1⟩, if_neg (fun h => c2 h.2.2), casc_idx (by omega),
      casc_idx b1.1, casc_keep (by omega) (by omega) (by omega) z2]
    simp
  · intro c0 c1 c2
    show casc n Dl (casc n Dl (casc n Dl S (k1 n)) (k2 n)) (k3 n) (idx n) = _
    have z2 : gap n (k2 n) = 0 := (gap2_iff n b2.1 b2.2).mpr ⟨c0, c1, rfl⟩
    have z3 : gap n (k3 n) = 0 := (gap3_iff n b3.1 b3.2).mpr ⟨c0, c1, c2, rfl⟩
    rw [if_pos c0, if_pos ⟨c0, c1⟩, if_pos ⟨c0, c1, c2⟩, casc_idx (by omega),
      casc_idx (by omega), casc_idx b1.1, casc_keep (by omega) (by omega) (by omega) z3,
      casc_keep (by omega) (by omega) (by omega) z3,
      casc_keep (by omega) (by omega) (by omega) z2]

end Oak.Stdlib.Intrusive.TimerWheel
