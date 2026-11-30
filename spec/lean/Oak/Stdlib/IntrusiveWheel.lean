import Oak.Stdlib.IntrusiveWheelModel

/-!
# Oak.Stdlib.IntrusiveWheel — the extracted timer wheel fires each timer at its deadline

Universal theorems about `wheel_init`, `wheel_add`, `wheel_cancel`,
`wheel_cascade` and `wheel_tick` of `stdlib/intrusive_hash.oak`, on the
extraction (`IntrusiveExtracted.lean`), for every hook array, every `u64`
tick and deadline and every fuel above the stated bound.

`Inv w links deadlines S`: the wheel header has a slot; the 257 hooks
`base .. base + 256` are the sentinels of 257 lists of one `Ring`, list
`k` denoting the sequence `S k`, no element of which is a sentinel
(`Lists`); the scratch list (`S 256`) is empty; and every timer `t` of
slot `k < 256` may sit there at the current tick with the deadline
`deadlines[t]` (`Good`, `Placed`). The abstract value is the set of armed
timers `Armed S` with the deadline function `Dof deadlines`; `S` also
keeps the order within each slot, which is the order of expiry.

* `wheel_init_spec`: on a `Ring` whose 257 sentinel hooks are unlinked,
  the result satisfies `Inv` with every slot empty and the given tick.
* `wheel_add_spec`: an in-range, unlinked hook that is not a sentinel and
  has a `deadlines` entry is appended to slot `slotIdx now d`; the armed
  set gains exactly that timer (`armed_add`), with deadline `d`.
* `wheel_cancel_armed`, `wheel_cancel_unarmed`: an armed timer is removed
  from its slot and left unlinked, and the armed set loses exactly it; a
  hook that is neither armed nor a sentinel changes no slot.
* `wheel_cascade_spec`: `wheel_cascade` of a slot is `casc`.
* `wheel_tick_spec`: one tick appends to `expired` exactly the armed
  timers with deadline at or before the current tick, in the order of
  `phase_order`; exactly the armed timers with a later deadline stay
  armed; the tick advances by one (wrapping at `2^64`, where every armed
  timer has just expired); `Inv` holds again.
* `wheel_run_spec`: `m` ticks from tick `n₀` (not wrapping). Tick `i`
  expires exactly the timers armed at the start whose deadline is `n₀ + i`
  (for `i = 0`: at or before `n₀`); the timers still armed are those with
  deadline `≥ n₀ + m`. So a timer armed with a deadline `d > n₀` expires
  at the tick at `d`, not before and not after, and once: the `expired`
  list has no repetition.
-/

namespace Oak.Stdlib.Intrusive.TimerWheel

open Oak.Stdlib.IntrusiveRing
open Oak.Stdlib.Intrusive

/-- The wheel header. -/
abbrev W (w : Array Wheel) : Wheel := w.getD 0 default

/-- Timer `t`'s deadline. -/
def Dof (deadlines : Array UInt64) (t : Nat) : UInt64 := deadlines.getD t 0

theorem Dof_set (a : Array UInt64) (k j : Nat) (v : UInt64) :
    Dof (a.setIfInBounds k v) j = if k = j ∧ k < a.size then v else Dof a j := by
  simp only [Dof, Array.getD, Array.size_setIfInBounds]
  by_cases hj : j < a.size
  · by_cases hk : k = j
    · subst hk
      simp [hj]
    · simp [hj, hk]
  · by_cases hk : k = j
    · subst hk
      simp [hj]
    · simp [hj, hk]

/-- The invariant of the timer wheel. -/
structure Inv (w : Array Wheel) (links : Array Link) (deadlines : Array UInt64)
    (S : Nat → List Nat) : Prop where
  wsize : 0 < w.size
  lists : Lists links (fun k => (W w).base.toNat + k) 257 S
  scratch : S 256 = []
  good : Good (W w).now (Dof deadlines) S

theorem Inv.base_le {w : Array Wheel} {links : Array Link} {deadlines : Array UInt64}
    {S : Nat → List Nat} (h : Inv w links deadlines S) :
    (W w).base.toNat + 257 ≤ links.size := by
  have : (W w).base.toNat + 256 < links.size := h.lists.lt 256 (by omega)
  omega

theorem lists_base {links : Array Link} {sen : Nat → Nat} {m : Nat} {S : Nat → List Nat}
    {b : Nat} (h : Lists links sen m S) (hm : 257 ≤ m) (hsen : ∀ k, k < 257 → sen k = b + k) :
    b + 257 ≤ 4294967296 := by
  have h1 := h.lt 256 (by omega)
  rw [hsen 256 (by omega)] at h1
  have h2 := h.ring.size_lt
  omega

/-- An armed timer is an in-range hook that is not a sentinel. -/
theorem Inv.armed {w : Array Wheel} {links : Array Link} {deadlines : Array UInt64}
    {S : Nat → List Nat} (h : Inv w links deadlines S) {t : Nat} (ha : Armed S t) :
    t < links.size ∧ ∀ k, k < 257 → t ≠ (W w).base.toNat + k := by
  obtain ⟨k, hk, ht⟩ := ha
  exact ⟨h.lists.mem_lt (by omega) ht, fun j hj => h.lists.nosent k (by omega) t ht j hj⟩

/-! ## `wheel_init` -/

theorem wheel_init_loop (base : UInt32) (hb : base.toNat + 257 ≤ 4294967296) :
    ∀ (r : Nat) (links : Array Link) (k : UInt32) (fuel : Nat),
      k.toNat + r = 257 → r < fuel →
      ∃ links' k', wheel_init.loop1 links base k fuel = some (links', k') ∧
        links'.size = links.size ∧
        (∀ j, base.toNat + k.toNat ≤ j → j < base.toNat + 257 → j < links.size →
          nextOf links' j = j ∧ prevOf links' j = j) ∧
        (∀ j, ¬ (base.toNat + k.toNat ≤ j ∧ j < base.toNat + 257) →
          links'.getD j default = links.getD j default) := by
  have hws : WHEEL_SENTINELS.toNat = 257 := rfl
  intro r
  induction r with
  | zero =>
    intro links k fuel hk hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hnot : ¬ k < WHEEL_SENTINELS := by
      rw [UInt32.lt_iff_toNat_lt, hws]
      omega
    refine ⟨links, k, by simp [wheel_init.loop1, hnot], rfl, fun j h1 h2 _ => by omega,
      fun _ _ => rfl⟩
  | succ r ih =>
    intro links k fuel hk hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hlt : k < WHEEL_SENTINELS := by
      rw [UInt32.lt_iff_toNat_lt, hws]
      omega
    have hk1 : (k + 1).toNat = k.toNat + 1 := by
      have h1 : (1 : UInt32).toNat = 1 := rfl
      rw [UInt32.toNat_add, h1]
      exact Nat.mod_eq_of_lt (by omega)
    have hbk : (base + k).toNat = base.toNat + k.toNat := by
      rw [UInt32.toNat_add]
      exact Nat.mod_eq_of_lt (by omega)
    obtain ⟨links', k', e, hsz, hin, hout⟩ :=
      ih (links.setIfInBounds (base + k).toNat ({ next := base + k, prev := base + k } : Link))
        (k + 1) f (by omega) (by omega)
    refine ⟨links', k', ?_, by simpa using hsz, fun j h1 h2 h3 => ?_, fun j hj => ?_⟩
    · rw [wheel_init.loop1, if_pos (decide_eq_true hlt)]
      exact e
    · by_cases c : j = base.toNat + k.toNat
      · have hg := hout j (by rw [hk1]; omega)
        unfold nextOf prevOf
        rw [hg, getD_set, if_pos ⟨by rw [hbk, c], by rw [hbk]; omega⟩]
        simp only
        rw [hbk, c]
        exact ⟨rfl, rfl⟩
      · exact hin j (by rw [hk1]; omega) h2 (by simpa using h3)
    · rw [hout j (by rw [hk1]; omega), getD_set, if_neg (by rw [hbk]; omega)]

/-- `wheel_init`, for any hook array: the 257 sentinel hooks are
self-linked, every other hook is untouched, and the header holds the base
and the tick. -/
theorem wheel_init_hooks (w : Array Wheel) (links : Array Link) (base : UInt32) (now : UInt64)
    (hb : base.toNat + 257 ≤ 4294967296) (fuel : Nat) (hf : 257 < fuel) :
    ∃ links', wheel_init w links base now fuel =
        some ((), w.setIfInBounds 0 ({ now := now, base := base } : Wheel), links') ∧
      links'.size = links.size ∧
      (∀ j, base.toNat ≤ j → j < base.toNat + 257 → j < links.size →
        nextOf links' j = j ∧ prevOf links' j = j) ∧
      (∀ j, ¬ (base.toNat ≤ j ∧ j < base.toNat + 257) →
        links'.getD j default = links.getD j default) := by
  have z0 : (0 : UInt32).toNat = 0 := rfl
  obtain ⟨links', k', e, hsz, hin, hout⟩ := wheel_init_loop base hb 257 links 0 fuel
    (by rw [z0]) hf
  refine ⟨links', ?_, hsz, fun j h1 h2 h3 => hin j (by rw [z0]; omega) h2 h3,
    fun j hj => hout j (by rw [z0]; omega)⟩
  unfold wheel_init
  simp only [e, bind, Option.bind, pure]

/-- **`wheel_init` establishes the invariant**: on a ring structure whose
257 sentinel hooks are unlinked, every slot is empty, the tick is `now`,
and no hook's links change. -/
theorem wheel_init_spec {w : Array Wheel} {links : Array Link} (deadlines : Array UInt64)
    {base : UInt32} (now : UInt64) (hw : 0 < w.size) (h : Ring links)
    (hb : base.toNat + 257 ≤ links.size)
    (hself : ∀ k, k < 257 → nextOf links (base.toNat + k) = base.toNat + k)
    (fuel : Nat) (hf : 257 < fuel) :
    ∃ w' links', wheel_init w links base now fuel = some ((), w', links') ∧
      W w' = { now := now, base := base } ∧ links'.size = links.size ∧
      (∀ j, nextOf links' j = nextOf links j ∧ prevOf links' j = prevOf links j) ∧
      Inv w' links' deadlines (fun _ => []) := by
  have hsl := h.size_lt
  obtain ⟨links', e, hsz, hin, hout⟩ := wheel_init_hooks w links base now (by omega) fuel hf
  have hW : W (w.setIfInBounds 0 ({ now := now, base := base } : Wheel)) =
      { now := now, base := base } := by
    simp [W, Array.getD, hw]
  have hsame : ∀ j, nextOf links' j = nextOf links j ∧ prevOf links' j = prevOf links j := by
    intro j
    by_cases c : base.toNat ≤ j ∧ j < base.toNat + 257
    · have hj : j < links.size := by omega
      have hn : nextOf links j = j := by
        have := hself (j - base.toNat) (by omega)
        rw [show base.toNat + (j - base.toNat) = j by omega] at this
        exact this
      have hp : prevOf links j = j := h.wf.self_prev hj hn
      rw [hn, hp]
      exact hin j c.1 c.2 hj
    · unfold nextOf prevOf
      rw [hout j c]
      exact ⟨rfl, rfl⟩
  have hring : Ring links' :=
    ⟨by rw [hsz]; exact hsl, by
      rw [hsz]
      exact h.wf.congr (fun j _ => (hsame j).1) (fun j _ => (hsame j).2)⟩
  refine ⟨_, links', e, hW, hsz, hsame, ⟨by simpa using hw, ⟨hring, ?_, ?_, ?_, ?_⟩, rfl, ?_⟩⟩
  · intro k hk
    rw [hW, hsz]
    simp only
    omega
  · intro k k' _ _ e
    rw [hW] at e
    simp only at e
    omega
  · intro k hk
    rw [hW]
    simp only
    exact isList_nil.mpr (by rw [(hsame _).1]; exact hself k hk)
  · intro k _ t ht
    simp at ht
  · intro k _ t ht
    simp at ht

/-! ## `wheel_add` and `wheel_cancel` -/

theorem armed_upd_push {S : Nat → List Nat} {k : Nat} (hk : k < 256) (i t : Nat) :
    Armed (upd S k (S k ++ [i])) t ↔ Armed S t ∨ t = i := by
  constructor
  · rintro ⟨j, hj, ht⟩
    by_cases c : j = k
    · subst c
      rw [upd_same] at ht
      rcases List.mem_append.mp ht with a | a
      · exact Or.inl ⟨j, hj, a⟩
      · exact Or.inr (by simpa using a)
    · rw [upd_other _ _ c] at ht
      exact Or.inl ⟨j, hj, ht⟩
  · rintro (⟨j, hj, ht⟩ | e)
    · by_cases c : j = k
      · subst c
        exact ⟨j, hj, by rw [upd_same]; exact List.mem_append_left _ ht⟩
      · exact ⟨j, hj, by rw [upd_other _ _ c]; exact ht⟩
    · exact ⟨k, hk, by rw [upd_same, e]; simp⟩

/-- **`wheel_add` arms the timer.** For an in-range, unlinked hook `i`
that is not a sentinel and has a `deadlines` entry: `deadlines[i]` becomes
`d`, the hook is appended to slot `slotIdx now d` — the slot the next tick
expires when `d ≤ now` (`slot_past`) — and the invariant holds. -/
theorem wheel_add_spec {w : Array Wheel} {links : Array Link} {deadlines : Array UInt64}
    {S : Nat → List Nat} (hI : Inv w links deadlines S) {i : UInt32} (d : UInt64)
    (hi : i.toNat < links.size) (hid : i.toNat < deadlines.size)
    (hself : nextOf links i.toNat = i.toNat)
    (hs : ∀ k, k < 257 → i.toNat ≠ (W w).base.toNat + k) (fuel : Nat) :
    ∃ links', wheel_add w links deadlines i d fuel =
        some ((), w, links', deadlines.setIfInBounds i.toNat d) ∧
      links'.size = links.size ∧
      Dof (deadlines.setIfInBounds i.toNat d) i.toNat = d ∧
      (∀ t, t ≠ i.toNat → Dof (deadlines.setIfInBounds i.toNat d) t = Dof deadlines t) ∧
      Inv w links' (deadlines.setIfInBounds i.toNat d)
        (upd S (slotIdx (W w).now d) (S (slotIdx (W w).now d) ++ [i.toNat])) := by
  have hbase := hI.base_le
  have hsl := hI.lists.ring.size_lt
  obtain ⟨r, hr, hrn⟩ := wheel_slot_spec (W w).base (W w).now d fuel (by omega)
  have hk := slot_lt (W w).now d
  have hL := hI.lists.push_back (k := slotIdx (W w).now d) (by omega) (p := r) (i := i)
    hrn hi hself hs
  have hd1 : Dof (deadlines.setIfInBounds i.toNat d) i.toNat = d := by
    rw [Dof_set, if_pos ⟨rfl, hid⟩]
  have hd2 : ∀ t, t ≠ i.toNat → Dof (deadlines.setIfInBounds i.toNat d) t = Dof deadlines t := by
    intro t ht
    rw [Dof_set, if_neg (fun h => ht h.1.symm)]
  refine ⟨insertBeforeArr links r i, ?_, by simp [insertBeforeArr], hd1, hd2,
    ⟨hI.wsize, hL, ?_, ?_⟩⟩
  · unfold wheel_add
    simp only [hr, list_insert_before_eq, bind, Option.bind, pure]
  · rw [upd_other _ _ (by omega)]
    exact hI.scratch
  · intro j hj t ht
    by_cases c : j = slotIdx (W w).now d
    · subst c
      rw [upd_same] at ht
      rcases List.mem_append.mp ht with a | a
      · have hne : t ≠ i.toNat := by
          intro e
          rw [e] at a
          exact (hI.lists.lists _ (by omega)).not_mem_of_self hself (hs _ (by omega)) a
        rw [hd2 t hne]
        exact hI.good _ hj t a
      · have e : t = i.toNat := by simpa using a
        rw [e, hd1]
        exact placed_slot _ _
    · rw [upd_other _ _ c] at ht
      have hne : t ≠ i.toNat := by
        intro e
        rw [e] at ht
        exact (hI.lists.lists j (by omega)).not_mem_of_self hself (hs j (by omega)) ht
      rw [hd2 t hne]
      exact hI.good j hj t ht

/-- The armed set after `wheel_add` is the old one and the new timer. -/
theorem armed_add {S : Nat → List Nat} (n d : UInt64) (i t : Nat) :
    Armed (upd S (slotIdx n d) (S (slotIdx n d) ++ [i])) t ↔ Armed S t ∨ t = i :=
  armed_upd_push (slot_lt n d) i t

/-- **`wheel_cancel` disarms an armed timer**: it is removed from its
slot, every other slot is as it was, the hook is left unlinked, and the
invariant holds. -/
theorem wheel_cancel_armed {w : Array Wheel} {links : Array Link} {deadlines : Array UInt64}
    {S : Nat → List Nat} (hI : Inv w links deadlines S) {i : UInt32} {k : Nat} (hk : k < 256)
    {l1 l2 : List Nat} (e : S k = l1 ++ i.toNat :: l2) (fuel : Nat) :
    wheel_cancel links i fuel = some ((), unlinkArr links i) ∧
      Inv w (unlinkArr links i) deadlines (upd S k (l1 ++ l2)) ∧
      nextOf (unlinkArr links i) i.toNat = i.toNat ∧
      (∀ t, Armed (upd S k (l1 ++ l2)) t ↔ Armed S t ∧ t ≠ i.toNat) := by
  obtain ⟨hL, hself⟩ := hI.lists.remove (k := k) (by omega) e
  have hnd : (l1 ++ i.toNat :: l2).Nodup := by
    rw [← e]
    exact (hI.lists.lists k (by omega)).nodup
  have hnot : i.toNat ∉ l1 ++ l2 := by
    intro hm
    have h1 := List.nodup_append.mp hnd
    rcases List.mem_append.mp hm with a | a
    · exact h1.2.2 _ a _ List.mem_cons_self rfl
    · exact (List.nodup_cons.mp h1.2.1).1 a
  have hsub : ∀ t, t ∈ l1 ++ l2 → t ∈ S k := by
    intro t ht
    rw [e]
    rcases List.mem_append.mp ht with a | a
    · exact List.mem_append_left _ a
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ a)
  refine ⟨rfl, ⟨hI.wsize, hL, ?_, ?_⟩, hself, fun t => ⟨?_, ?_⟩⟩
  · rw [upd_other _ _ (by omega)]
    exact hI.scratch
  · intro j hj t ht
    by_cases c : j = k
    · subst c
      rw [upd_same] at ht
      exact hI.good j hj t (hsub t ht)
    · rw [upd_other _ _ c] at ht
      exact hI.good j hj t ht
  · rintro ⟨j, hj, ht⟩
    by_cases c : j = k
    · subst c
      rw [upd_same] at ht
      exact ⟨⟨j, hj, hsub t ht⟩, fun e2 => hnot (e2 ▸ ht)⟩
    · rw [upd_other _ _ c] at ht
      refine ⟨⟨j, hj, ht⟩, fun e2 => ?_⟩
      rw [e2] at ht
      exact hI.lists.disj (k := k) (k' := j) (by omega) (by omega) (Ne.symm c)
        (by rw [e]; simp) ht
  · rintro ⟨⟨j, hj, ht⟩, hne⟩
    by_cases c : j = k
    · subst c
      refine ⟨j, hj, ?_⟩
      rw [upd_same]
      rw [e] at ht
      rcases List.mem_append.mp ht with a | a
      · exact List.mem_append_left _ a
      · rcases List.mem_cons.mp a with a | a
        · exact absurd a hne
        · exact List.mem_append_right _ a
    · exact ⟨j, hj, by rw [upd_other _ _ c]; exact ht⟩

/-- **`wheel_cancel` of a hook that is not armed** — unlinked, or in a
list outside the wheel such as `expired` — changes no slot. The hook must
be in range and must not be one of the wheel's sentinels. -/
theorem wheel_cancel_unarmed {w : Array Wheel} {links : Array Link} {deadlines : Array UInt64}
    {S : Nat → List Nat} (hI : Inv w links deadlines S) {i : UInt32} (hi : i.toNat < links.size)
    (hs : ∀ k, k < 257 → i.toNat ≠ (W w).base.toNat + k) (hn : ¬ Armed S i.toNat) (fuel : Nat) :
    wheel_cancel links i fuel = some ((), unlinkArr links i) ∧
      Inv w (unlinkArr links i) deadlines S := by
  refine ⟨rfl, ⟨hI.wsize, hI.lists.unlink_frame hi hs (fun j hj hm => ?_), hI.scratch, hI.good⟩⟩
  by_cases c : j = 256
  · rw [c, hI.scratch] at hm
    simp at hm
  · exact hn ⟨j, by omega, hm⟩

end Oak.Stdlib.Intrusive.TimerWheel
