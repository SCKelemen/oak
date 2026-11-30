import Oak.Stdlib.IntrusiveWheel

/-!
# Oak.Stdlib.IntrusiveWheelTick — `wheel_cascade`, `wheel_tick` and runs of ticks

The loop of `wheel_cascade` and the tick of the timer wheel of
`stdlib/intrusive_hash.oak`, on the extraction. The module doc of
`Oak.Stdlib.IntrusiveWheel` states the invariant and lists the theorems.

* `cascade_loop`, `wheel_cascade_spec`: `wheel_cascade` of a slot is
  `casc`, over any family of lists that contains the wheel's 257 (so the
  caller's `expired` list is framed). The step bound `len(links)` of the
  loop is never reached: a slot holds fewer timers than the array has
  hooks.
* `wheel_tick_refines`: `wheel_tick` is `phase` followed by the splice of
  slot `now mod 64` onto `expired`.
* `wheel_tick_spec`: the tick in terms of the armed set.
* `wheel_run_spec`: `m` ticks.
* `add_without_deadline_entry_fires_early`, `cancel_sentinel_strands_timers`
  (evaluated by the kernel): two preconditions the code does not check.
-/

namespace Oak.Stdlib.Intrusive.TimerWheel

open Oak.Stdlib.IntrusiveRing
open Oak.Stdlib.Intrusive

/-! ## `wheel_cascade` -/

theorem cascade_loop (deadlines : Array UInt64) (base : UInt32) (now : UInt64)
    (scratch bound : UInt32) (sen : Nat → Nat) (m : Nat) (hm : 257 ≤ m)
    (hsen : ∀ k, k < 257 → sen k = base.toNat + k) (hscr : scratch.toNat = base.toNat + 256) :
    ∀ (R : List Nat) (links : Array Link) (S : Nat → List Nat) (steps : UInt32) (fuel : Nat),
      Lists links sen m S → S 256 = R → bound.toNat = links.size →
      steps.toNat + R.length < links.size → R.length < fuel →
      ∃ links' steps' i', wheel_cascade.loop1 links deadlines base now scratch bound steps
          (links.getD scratch.toNat default).next fuel = some (links', steps', i') ∧
        links'.size = links.size ∧
        Lists links' sen m (fun j => if j = 256 then [] else
          S j ++ R.filter (fun t => decide (slotIdx now (Dof deadlines t) = j))) := by
  intro R
  induction R with
  | nil =>
    intro links S steps fuel hL hR hb hst hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    have hl := hL.lists 256 (by omega)
    rw [hR, hsen 256 (by omega), ← hscr] at hl
    have hi : (links.getD scratch.toNat default).next = scratch :=
      UInt32.toNat_inj.mp (isList_nil.mp hl)
    refine ⟨links, steps, scratch, ?_, rfl, hL.congr (fun j hj => ?_)⟩
    · rw [hi, wheel_cascade.loop1]
      simp
    · by_cases c : j = 256
      · rw [if_pos c, c, hR]
      · rw [if_neg c]
        simp
  | cons t R ih =>
    intro links S steps fuel hL hR hb hst hf
    simp only [List.length_cons] at hst hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hl := hL.lists 256 (by omega)
    rw [hR, hsen 256 (by omega), ← hscr] at hl
    have hit0 : (links.getD scratch.toNat default).next.toNat = t := hl.head
    generalize (links.getD scratch.toNat default).next = i at hit0
    have htm : t ∈ S 256 := by rw [hR]; exact List.mem_cons_self
    have hts : ∀ j, j < m → i.toNat ≠ sen j := fun j hj => by
      rw [hit0]
      exact hL.nosent 256 (by omega) t htm j hj
    have hne : i ≠ scratch := by
      intro e
      apply hts 256 (by omega)
      rw [e, hscr, hsen 256 (by omega)]
    have hsl := hL.ring.size_lt
    have hlt : steps < bound := UInt32.lt_iff_toNat_lt.mpr (by rw [hb]; omega)
    have hcond : ((i != scratch) && decide (steps < bound)) = true := by simp [hne, hlt]
    have hilt : i.toNat < links.size := by rw [hit0]; exact hL.mem_lt (by omega) htm
    obtain ⟨hL1, hself⟩ := hL.remove (k := 256) (by omega) (i := i) (l1 := []) (l2 := R)
      (by simp [hR, hit0])
    obtain ⟨r, hr, hrn⟩ := wheel_slot_spec base now (deadlines.getD i.toNat 0) f
      (lists_base hL hm hsen)
    have hk := slot_lt now (deadlines.getD i.toNat 0)
    have hkD : slotIdx now (deadlines.getD i.toNat 0) = slotIdx now (Dof deadlines t) := by
      rw [hit0]
      rfl
    have hL2 := hL1.push_back (k := slotIdx now (deadlines.getD i.toNat 0)) (by omega) (p := r)
      (i := i) (by rw [hrn, hsen _ (by omega)]) (by rw [unlinkArr_size]; exact hilt) hself hts
    have hs1 : (steps + 1).toNat = steps.toNat + 1 := by
      have h1 : (1 : UInt32).toNat = 1 := rfl
      rw [UInt32.toNat_add, h1]
      exact Nat.mod_eq_of_lt (by omega)
    have hsz2 : (insertBeforeArr (unlinkArr links i) r i).size = links.size := by
      simp [insertBeforeArr]
    obtain ⟨links', steps', i', e, hsz, hL'⟩ := ih (insertBeforeArr (unlinkArr links i) r i) _
      (steps + 1) f hL2
      (by rw [upd_other (k := slotIdx now (deadlines.getD i.toNat 0)) _ _ (Nat.ne_of_gt hk),
            upd_same]; simp)
      (by rw [hsz2]; exact hb) (by rw [hsz2, hs1]; omega) (by omega)
    refine ⟨links', steps', i', ?_, by rw [hsz, hsz2], hL'.congr (fun j hj => ?_)⟩
    · rw [wheel_cascade.loop1, if_pos hcond]
      simp only [list_unlink_eq, hr, list_insert_before_eq, bind, Option.bind]
      exact e
    · by_cases c : j = 256
      · rw [if_pos c, if_pos c]
      · rw [if_neg c, if_neg c, List.filter_cons]
        by_cases c2 : j = slotIdx now (deadlines.getD i.toNat 0)
        · have hp : decide (slotIdx now (Dof deadlines t) = j) = true := by
            rw [← hkD, c2]
            simp
          rw [if_pos hp, c2, upd_same, upd_other (k := 256) _ _ (Nat.ne_of_lt hk), hit0]
          simp
        · have hp : ¬ decide (slotIdx now (Dof deadlines t) = j) = true := by
            rw [← hkD]
            simpa using Ne.symm c2
          rw [if_neg hp, upd_other _ _ c2, upd_other _ _ c]

/-- **`wheel_cascade` re-places every timer of a slot by its deadline**:
the result is `casc`, the timers appended in order to the slots
`wheel_slot` names. Over any family of lists containing the wheel's. -/
theorem wheel_cascade_spec {w : Array Wheel} {links : Array Link} (deadlines : Array UInt64)
    {sen : Nat → Nat} {m : Nat} {S : Nat → List Nat} (hm : 257 ≤ m)
    (hsen : ∀ k, k < 257 → sen k = (W w).base.toNat + k) (hL : Lists links sen m S)
    (hS : S 256 = []) {k : Nat} (hk : k < 256) {slot : UInt32}
    (hslot : slot.toNat = (W w).base.toNat + k) (fuel : Nat) (hf : links.size < fuel) :
    ∃ links', wheel_cascade w links deadlines slot fuel = some ((), w, links', deadlines) ∧
      links'.size = links.size ∧ Lists links' sen m (casc (W w).now (Dof deadlines) S k) := by
  have hbase := lists_base hL hm hsen
  have hsl := hL.ring.size_lt
  have z256 : (256 : UInt32).toNat = 256 := rfl
  have z0 : (0 : UInt32).toNat = 0 := rfl
  have hscr : ((W w).base + 256).toNat = (W w).base.toNat + 256 := by
    have := add_const_toNat (W w).base 256 (by rw [z256]; omega)
    rw [z256] at this
    exact this
  obtain ⟨links1, e1, hsz1, hL1⟩ := hL.splice (k := k) (k' := 256) (by omega) (by omega)
    (by omega) (p := (W w).base + 256) (src := slot) (by rw [hscr, hsen 256 (by omega)])
    (by rw [hslot, hsen k (by omega)]) fuel
  have hb : links1.size.toUInt32.toNat = links1.size := by
    rw [Nat.toUInt32, UInt32.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by rw [hsz1]; exact hsl)
  have hlen := hL.length_lt (k := k) (by omega)
  obtain ⟨links', steps', i', e2, hsz2, hL2⟩ := cascade_loop deadlines (W w).base (W w).now
    ((W w).base + 256) links1.size.toUInt32 sen m hm hsen hscr (S k) links1 _ 0 fuel hL1
    (by rw [upd_same, hS]; simp) hb (by rw [z0, hsz1]; omega) (by omega)
  refine ⟨links', ?_, by rw [hsz2, hsz1], hL2.congr (fun j hj => ?_)⟩
  · unfold wheel_cascade
    simp only [W] at e1 e2
    simp only [e1, e2, bind, Option.bind, pure]
  · unfold casc
    by_cases c : j = 256
    · rw [if_pos c, if_pos c]
    · rw [if_neg c, if_neg c, upd_other _ _ c]
      by_cases c2 : j = k
      · rw [if_pos c2, c2, upd_same]
      · rw [if_neg c2, upd_other _ _ c2]

/-! ## `wheel_tick` -/

/-- The cascades of `wheel_tick`, as the extraction writes them. -/
def cascades (base : UInt32) (now : UInt64) (w : Array Wheel) (links : Array Link)
    (deadlines : Array UInt64) (fuel : Nat) : Option (Array Wheel × Array Link × Array UInt64) :=
  (if (((now &&& (63 : UInt64)).toUInt32) == (0 : UInt32)) then (do
      let i1 : UInt32 := (((now >>> (6 : UInt64)) &&& (63 : UInt64)).toUInt32)
      let (_, w, links, deadlines) ← wheel_cascade w links deadlines ((base + (64 : UInt32)) + i1) fuel
      let (w, links, deadlines) ← (if (i1 == (0 : UInt32)) then (do
          let i2 : UInt32 := (((now >>> (12 : UInt64)) &&& (63 : UInt64)).toUInt32)
          let (_, w, links, deadlines) ← wheel_cascade w links deadlines ((base + (128 : UInt32)) + i2) fuel
          let (w, links, deadlines) ← (if (i2 == (0 : UInt32)) then (do
              let i3 : UInt32 := (((now >>> (18 : UInt64)) &&& (63 : UInt64)).toUInt32)
              let (_, w, links, deadlines) ← wheel_cascade w links deadlines ((base + (192 : UInt32)) + i3) fuel
              pure (w, links, deadlines))
            else (do
              pure (w, links, deadlines)))
          pure (w, links, deadlines))
        else (do
          pure (w, links, deadlines)))
      pure (w, links, deadlines))
    else (do
      pure (w, links, deadlines)))

theorem wheel_tick_eq (w : Array Wheel) (links : Array Link) (deadlines : Array UInt64)
    (expired : UInt32) (fuel : Nat) :
    wheel_tick w links deadlines expired fuel =
      (cascades (W w).base (W w).now w links deadlines fuel).bind (fun x =>
        (list_splice x.2.1 expired ((W w).base + ((W w).now &&& 63).toUInt32) fuel).bind (fun y =>
          some ((), x.1.setIfInBounds 0 { (x.1.getD 0 default) with now := (W w).now + 1 },
            y.2, x.2.2))) := by
  rfl

/-- The cascades of `wheel_tick` are `phase`. -/
theorem cascades_spec {w : Array Wheel} {links : Array Link} (deadlines : Array UInt64)
    {sen : Nat → Nat} {m : Nat} {S : Nat → List Nat} (hm : 257 ≤ m)
    (hsen : ∀ k, k < 257 → sen k = (W w).base.toNat + k) (hL : Lists links sen m S)
    (hS : S 256 = []) (fuel : Nat) (hf : links.size < fuel) :
    ∃ links', cascades (W w).base (W w).now w links deadlines fuel = some (w, links', deadlines) ∧
      links'.size = links.size ∧ Lists links' sen m (phase (W w).now (Dof deadlines) S) := by
  have hbase := lists_base hL hm hsen
  have z64 : (64 : UInt32).toNat = 64 := rfl
  have z128 : (128 : UInt32).toNat = 128 := rfl
  have z192 : (192 : UInt32).toNat = 192 := rfl
  by_cases c0 : (W w).now &&& 63 = 0
  case neg =>
    have h0 : ¬ ((((W w).now &&& 63).toUInt32 == 0) = true) :=
      fun h => c0 ((trunc_eq_zero _).mp h)
    refine ⟨links, ?_, rfl, ?_⟩
    · unfold cascades
      rw [if_neg h0]
      rfl
    · unfold phase
      rw [if_neg c0]
      exact hL
  have h0 := (trunc_eq_zero (W w).now).mpr c0
  have hs1 : ((W w).base + (64 : UInt32) + (((W w).now >>> 6) &&& 63).toUInt32).toNat =
      (W w).base.toNat + k1 (W w).now :=
    add_digit_toNat (W w).base 64 _ (and63_toNat_lt _) (by omega) hbase _
      (add_const_toNat _ 64 (by rw [z64]; omega))
  have b1 := k1_bounds (W w).now
  obtain ⟨links1, e1, hsz1, hL1⟩ := wheel_cascade_spec deadlines hm hsen hL hS
    (k := k1 (W w).now) (by omega) hs1 fuel hf
  by_cases c1 : ((W w).now >>> 6) &&& 63 = 0
  case neg =>
    have h1 : ¬ (((((W w).now >>> 6) &&& 63).toUInt32 == 0) = true) :=
      fun h => c1 ((trunc_eq_zero _).mp h)
    refine ⟨links1, ?_, hsz1, ?_⟩
    · unfold cascades
      rw [if_pos h0]
      simp only [e1, bind, Option.bind]
      rw [if_neg h1]
      rfl
    · unfold phase
      rw [if_pos c0, if_neg c1]
      exact hL1
  have h1 := (trunc_eq_zero ((W w).now >>> 6)).mpr c1
  have hs2 : ((W w).base + (128 : UInt32) + (((W w).now >>> 12) &&& 63).toUInt32).toNat =
      (W w).base.toNat + k2 (W w).now :=
    add_digit_toNat (W w).base 128 _ (and63_toNat_lt _) (by omega) hbase _
      (add_const_toNat _ 128 (by rw [z128]; omega))
  have b2 := k2_bounds (W w).now
  obtain ⟨links2, e2, hsz2, hL2⟩ := wheel_cascade_spec deadlines hm hsen hL1 (casc_scratch _)
    (k := k2 (W w).now) (by omega) hs2 fuel (by rw [hsz1]; exact hf)
  by_cases c2 : ((W w).now >>> 12) &&& 63 = 0
  case neg =>
    have h2 : ¬ (((((W w).now >>> 12) &&& 63).toUInt32 == 0) = true) :=
      fun h => c2 ((trunc_eq_zero _).mp h)
    refine ⟨links2, ?_, by rw [hsz2, hsz1], ?_⟩
    · unfold cascades
      rw [if_pos h0]
      simp only [e1, bind, Option.bind]
      rw [if_pos h1]
      simp only [e2]
      rw [if_neg h2]
      rfl
    · unfold phase
      rw [if_pos c0, if_pos c1, if_neg c2]
      exact hL2
  have h2 := (trunc_eq_zero ((W w).now >>> 12)).mpr c2
  have hs3 : ((W w).base + (192 : UInt32) + (((W w).now >>> 18) &&& 63).toUInt32).toNat =
      (W w).base.toNat + k3 (W w).now :=
    add_digit_toNat (W w).base 192 _ (and63_toNat_lt _) (by omega) hbase _
      (add_const_toNat _ 192 (by rw [z192]; omega))
  have b3 := k3_bounds (W w).now
  obtain ⟨links3, e3, hsz3, hL3⟩ := wheel_cascade_spec deadlines hm hsen hL2 (casc_scratch _)
    (k := k3 (W w).now) (by omega) hs3 fuel (by rw [hsz2, hsz1]; exact hf)
  refine ⟨links3, ?_, by rw [hsz3, hsz2, hsz1], ?_⟩
  · unfold cascades
    rw [if_pos h0]
    simp only [e1, bind, Option.bind]
    rw [if_pos h1]
    simp only [e2]
    rw [if_pos h2]
    simp only [e3]
    rfl
  · unfold phase
    rw [if_pos c0, if_pos c1, if_pos c2]
    exact hL3

/-- The sentinels of the wheel and the caller's `expired` list. -/
def senX (b e : Nat) : Nat → Nat := fun j => if j < 257 then b + j else e

/-- The sequences of the wheel and of the caller's `expired` list. -/
def seqX (S : Nat → List Nat) (es : List Nat) : Nat → List Nat :=
  fun j => if j < 257 then S j else es

/-- The wheel's lists and a list outside the wheel are one family. -/
theorem Inv.withExpired {w : Array Wheel} {links : Array Link} {deadlines : Array UInt64}
    {S : Nat → List Nat} (hI : Inv w links deadlines S) {e : Nat} {es : List Nat}
    (he : e < links.size) (hout : ∀ k, k < 257 → e ≠ (W w).base.toNat + k)
    (hes : ListAt links e es) (hesn : ∀ x, x ∈ es → ∀ k, k < 257 → x ≠ (W w).base.toNat + k) :
    Lists links (senX (W w).base.toNat e) 258 (seqX S es) := by
  refine ⟨hI.lists.ring, fun j hj => ?_, fun j j' hj hj' e2 => ?_, fun j hj => ?_,
    fun j hj t ht j' hj' => ?_⟩
  · unfold senX
    by_cases a : j < 257
    · rw [if_pos a]
      exact hI.lists.lt j a
    · rw [if_neg a]
      exact he
  · unfold senX at e2
    by_cases a : j < 257 <;> by_cases b : j' < 257
    · rw [if_pos a, if_pos b] at e2
      omega
    · rw [if_pos a, if_neg b] at e2
      exact absurd e2.symm (hout j a)
    · rw [if_neg a, if_pos b] at e2
      exact absurd e2 (hout j' b)
    · omega
  · unfold senX seqX
    by_cases a : j < 257
    · rw [if_pos a, if_pos a]
      exact hI.lists.lists j a
    · rw [if_neg a, if_neg a]
      exact hes
  · unfold seqX at ht
    unfold senX
    by_cases a : j < 257 <;> by_cases b : j' < 257
    · rw [if_pos a] at ht
      rw [if_pos b]
      exact hI.lists.nosent j a t ht j' b
    · rw [if_pos a] at ht
      rw [if_neg b]
      intro e2
      have hR : ∀ x, x ∈ e :: es → nextOf links x ∈ e :: es := fun x hx => hes.next_mem hx
      have hmem := IsList.sentinel_mem (hI.lists.lists j a) hR (x := t)
        (List.mem_cons_of_mem _ ht) (by rw [e2]; exact List.mem_cons_self)
      rcases List.mem_cons.mp hmem with e3 | e3
      · exact hout j a e3.symm
      · exact hesn _ e3 j a rfl
    · rw [if_neg a] at ht
      rw [if_pos b]
      exact hesn t ht j' b
    · rw [if_neg a] at ht
      rw [if_neg b]
      intro e2
      exact hes.fresh (e2 ▸ ht)

/-- **`wheel_tick` refines the tick on sequences.** The wheel's slots
become `tickM`, the sequence `phase … (idx now)` is appended to the
caller's `expired` list, and the header's tick advances by one. `expired`
is an in-range sentinel outside the wheel whose list holds no wheel
sentinel. -/
theorem wheel_tick_refines {w : Array Wheel} {links : Array Link} {deadlines : Array UInt64}
    {S : Nat → List Nat} (hI : Inv w links deadlines S) {expired : UInt32} {es : List Nat}
    (he : expired.toNat < links.size)
    (hout : ∀ k, k < 257 → expired.toNat ≠ (W w).base.toNat + k)
    (hes : ListAt links expired.toNat es)
    (hesn : ∀ x, x ∈ es → ∀ k, k < 257 → x ≠ (W w).base.toNat + k)
    (fuel : Nat) (hf : links.size < fuel) :
    ∃ w' links', wheel_tick w links deadlines expired fuel = some ((), w', links', deadlines) ∧
      0 < w'.size ∧ W w' = { now := (W w).now + 1, base := (W w).base } ∧
      links'.size = links.size ∧
      Lists links' (fun k => (W w).base.toNat + k) 257 (tickM (W w).now (Dof deadlines) S) ∧
      ListAt links' expired.toNat
        (es ++ phase (W w).now (Dof deadlines) S (idx (W w).now)) := by
  have hX := hI.withExpired he hout hes hesn
  have hbase := hI.base_le
  have hsl := hI.lists.ring.size_lt
  have hi := idx_lt (W w).now
  obtain ⟨links1, e1, hsz1, hL1⟩ := cascades_spec deadlines (m := 258) (by omega)
    (fun k hk => by unfold senX; rw [if_pos hk]) hX
    (by unfold seqX; rw [if_pos (by omega)]; exact hI.scratch) fuel hf
  have hsrc : ((W w).base + ((W w).now &&& 63).toUInt32).toNat =
      senX (W w).base.toNat expired.toNat (idx (W w).now) := by
    have := add_digit_toNat (W w).base 0 ((W w).now &&& 63) (and63_toNat_lt _) (by omega)
      (by omega) (W w).base rfl
    rw [Nat.zero_add] at this
    unfold senX
    rw [if_pos (by omega)]
    exact this
  obtain ⟨links2, e2, hsz2, hL2⟩ := hL1.splice (k := idx (W w).now) (k' := 257) (by omega)
    (by omega) (by omega) (p := expired) (src := (W w).base + ((W w).now &&& 63).toUInt32)
    (by unfold senX; rw [if_neg (by omega)]) hsrc fuel
  have P257 : phase (W w).now (Dof deadlines) (seqX S es) 257 = es := by
    rw [phase_out (by omega)]
    unfold seqX
    rw [if_neg (by omega)]
  have Pj : ∀ j, j < 257 → phase (W w).now (Dof deadlines) (seqX S es) j =
      phase (W w).now (Dof deadlines) S j :=
    phase_congr (m := 257) (by omega) (fun j hj => by unfold seqX; rw [if_pos hj])
  refine ⟨w.setIfInBounds 0 { (w.getD 0 default) with now := (W w).now + 1 }, links2, ?_,
    by simpa using hI.wsize, ?_, by rw [hsz2, hsz1], ?_, ?_⟩
  · rw [wheel_tick_eq]
    simp only [e1, e2, Option.bind]
  · simp [W, Array.getD, hI.wsize]
  · refine hL2.sub (m' := 257) (by omega) (fun k hk => by unfold senX; rw [if_pos hk])
      (fun k hk => ?_)
    rw [upd_other (k := 257) _ _ (Nat.ne_of_lt hk)]
    unfold tickM
    by_cases c : k = idx (W w).now
    · rw [c, upd_same, upd_same]
    · rw [upd_other _ _ c, upd_other _ _ c, Pj k hk]
  · have := hL2.lists 257 (by omega)
    rw [upd_same, P257, Pj _ (by omega)] at this
    unfold senX at this
    rw [if_neg (by omega)] at this
    exact this

/-- **One tick fires exactly the due timers, in order, and keeps the
rest.** On a wheel satisfying `Inv`, with `expired` an in-range sentinel
outside the wheel whose list holds no wheel sentinel and fuel above
`len(links)`:

* the timers appended to `expired` are exactly the armed timers with
  deadline at or before the current tick — none early, none left behind;
* they are appended in the order of `phase_order`: the level-0 slot of
  the tick, then the due timers of the cascaded level-1, level-2 and
  level-3 slots;
* exactly the armed timers with a later deadline stay armed, and the
  invariant holds at the next tick (`now + 1`, wrapping at `2^64`, where
  nothing stays armed);
* `deadlines` is unchanged. -/
theorem wheel_tick_spec {w : Array Wheel} {links : Array Link} {deadlines : Array UInt64}
    {S : Nat → List Nat} (hI : Inv w links deadlines S) {expired : UInt32} {es : List Nat}
    (he : expired.toNat < links.size)
    (hout : ∀ k, k < 257 → expired.toNat ≠ (W w).base.toNat + k)
    (hes : ListAt links expired.toNat es)
    (hesn : ∀ x, x ∈ es → ∀ k, k < 257 → x ≠ (W w).base.toNat + k)
    (fuel : Nat) (hf : links.size < fuel) :
    ∃ w' links' S' F, wheel_tick w links deadlines expired fuel =
        some ((), w', links', deadlines) ∧
      Inv w' links' deadlines S' ∧
      (W w').now = (W w).now + 1 ∧ (W w').base = (W w).base ∧ links'.size = links.size ∧
      ListAt links' expired.toNat (es ++ F) ∧
      (∀ t, t ∈ F ↔ Armed S t ∧ Dof deadlines t ≤ (W w).now) ∧
      (∀ t, Armed S' t ↔ Armed S t ∧ (W w).now < Dof deadlines t) ∧
      F = S (idx (W w).now)
        ++ (if (W w).now &&& 63 = 0 then dueOf (W w).now (Dof deadlines) (S (k1 (W w).now))
            else [])
        ++ (if (W w).now &&& 63 = 0 ∧ ((W w).now >>> 6) &&& 63 = 0 then
              dueOf (W w).now (Dof deadlines) (S (k2 (W w).now)) else [])
        ++ (if (W w).now &&& 63 = 0 ∧ ((W w).now >>> 6) &&& 63 = 0 ∧
              ((W w).now >>> 12) &&& 63 = 0 then
              dueOf (W w).now (Dof deadlines) (S (k3 (W w).now)) else []) := by
  obtain ⟨w', links', e, hw', hW, hsz, hL, hE⟩ := wheel_tick_refines hI he hout hes hesn fuel hf
  have hi := idx_lt (W w).now
  have hn : (W w').now = (W w).now + 1 := by rw [hW]
  have hb : (W w').base = (W w).base := by rw [hW]
  refine ⟨w', links', tickM (W w).now (Dof deadlines) S,
    phase (W w).now (Dof deadlines) S (idx (W w).now), e, ⟨hw', ?_, ?_, ?_⟩, hn, hb, hsz, hE,
    fired_iff hI.good, rest_iff hI.good, phase_order _ _ _⟩
  · rw [hb]
    exact hL
  · unfold tickM
    have h256 : (256 : Nat) ≠ idx (W w).now := by omega
    rw [upd_other _ _ h256]
    exact phase_scratch hI.scratch
  · rw [hn]
    exact tick_good hI.good

/-! ## Runs of ticks -/

/-- `m` calls of `wheel_tick`. -/
def wheel_run : Nat → Array Wheel → Array Link → Array UInt64 → UInt32 → Nat →
    Option (Array Wheel × Array Link × Array UInt64)
  | 0, w, links, deadlines, _, _ => some (w, links, deadlines)
  | m + 1, w, links, deadlines, expired, fuel =>
    (wheel_tick w links deadlines expired fuel).bind (fun r =>
      wheel_run m r.2.1 r.2.2.1 r.2.2.2 expired fuel)

/-- **Every armed timer fires exactly once, at its deadline tick.** `m`
ticks from tick `n₀`, with `n₀ + m < 2^64`. The `expired` list grows by
the batches `Fs`, one per tick; batch `i`, appended by the tick at
`n₀ + i`, holds exactly the timers armed at the start whose deadline is
`n₀ + i` — for `i = 0`, at or before `n₀`. The timers still armed
afterwards are, for `m > 0`, exactly those with deadline `≥ n₀ + m`. The list
`es ++ Fs.flatten` denotes a list (`ListAt`), so it has no repetition: no
timer fires twice. -/
theorem wheel_run_spec {deadlines : Array UInt64} {expired : UInt32} (fuel : Nat) :
    ∀ (m : Nat) {w : Array Wheel} {links : Array Link} {S : Nat → List Nat} {es : List Nat},
      Inv w links deadlines S → expired.toNat < links.size →
      (∀ k, k < 257 → expired.toNat ≠ (W w).base.toNat + k) →
      ListAt links expired.toNat es →
      (∀ x, x ∈ es → ∀ k, k < 257 → x ≠ (W w).base.toNat + k) →
      links.size < fuel → (W w).now.toNat + m < 18446744073709551616 →
      ∃ (w' : Array Wheel) (links' : Array Link) (S' : Nat → List Nat) (Fs : List (List Nat)),
        wheel_run m w links deadlines expired fuel =
          some (w', links', deadlines) ∧
        Inv w' links' deadlines S' ∧
        (W w').now.toNat = (W w).now.toNat + m ∧ (W w').base = (W w).base ∧
        links'.size = links.size ∧
        ListAt links' expired.toNat (es ++ Fs.flatten) ∧ Fs.length = m ∧
        (∀ i, i < m → ∀ t, t ∈ Fs.getD i [] ↔ Armed S t ∧
          ((i = 0 ∧ (Dof deadlines t).toNat ≤ (W w).now.toNat) ∨
            (0 < i ∧ (Dof deadlines t).toNat = (W w).now.toNat + i))) ∧
        (∀ t, Armed S' t ↔ Armed S t ∧
          (0 < m → (W w).now.toNat + m ≤ (Dof deadlines t).toNat)) := by
  intro m
  induction m with
  | zero =>
    intro w links S es hI he hout hes hesn hf hm
    exact ⟨w, links, S, [], rfl, hI, rfl, rfl, rfl, by simpa using hes, rfl,
      fun i hi => by omega, fun t => ⟨fun h => ⟨h, fun h0 => by omega⟩, fun h => h.1⟩⟩
  | succ m ih =>
    intro w links S es hI he hout hes hesn hf hm
    obtain ⟨w1, links1, S1, F, e1, hI1, hn1, hb1, hsz1, hE1, hF, hA, _⟩ :=
      wheel_tick_spec hI he hout hes hesn fuel hf
    have hn1' : (W w1).now.toNat = (W w).now.toNat + 1 := by
      have h1 : (1 : UInt64).toNat = 1 := rfl
      rw [hn1, UInt64.toNat_add, h1]
      exact Nat.mod_eq_of_lt (by omega)
    obtain ⟨w', links', S', Fs, e2, hI', hn', hb', hsz', hE', hlen, hFs, hA'⟩ :=
      ih (w := w1) (links := links1) (S := S1) (es := es ++ F) hI1 (by rw [hsz1]; exact he)
        (by rw [hb1]; exact hout) hE1
        (fun x hx k hk => by
          rw [hb1]
          rcases List.mem_append.mp hx with a | a
          · exact hesn x a k hk
          · exact (hI.armed ((hF x).mp a).1).2 k hk)
        (by rw [hsz1]; exact hf) (by rw [hn1']; omega)
    refine ⟨w', links', S', F :: Fs, ?_, hI', by rw [hn', hn1']; omega, by rw [hb', hb1],
      by rw [hsz', hsz1], by simpa [List.append_assoc] using hE', by simp [hlen],
      fun i hi t => ?_, fun t => ?_⟩
    · unfold wheel_run
      simp only [e1, Option.bind]
      exact e2
    · cases i with
      | zero =>
        rw [List.getD_cons_zero, hF t, UInt64.le_iff_toNat_le]
        constructor
        · rintro ⟨ha, hd⟩
          exact ⟨ha, Or.inl ⟨rfl, hd⟩⟩
        · rintro ⟨ha, hd | hd⟩
          · exact ⟨ha, hd.2⟩
          · exact absurd hd.1 (by omega)
      | succ i =>
        rw [List.getD_cons_succ, hFs i (by omega) t, hA t, UInt64.lt_iff_toNat_lt, hn1']
        constructor
        · rintro ⟨⟨ha, hlt⟩, hd⟩
          refine ⟨ha, Or.inr ⟨by omega, ?_⟩⟩
          omega
        · rintro ⟨ha, hd⟩
          refine ⟨⟨ha, by omega⟩, ?_⟩
          omega
    · rw [hA' t, hA t, UInt64.lt_iff_toNat_lt, hn1']
      constructor
      · rintro ⟨⟨ha, hlt⟩, hd⟩
        refine ⟨ha, fun _ => ?_⟩
        by_cases hm0 : 0 < m
        · have := hd hm0
          omega
        · omega
      · rintro ⟨ha, hd⟩
        have := hd (by omega)
        exact ⟨⟨ha, by omega⟩, fun _ => by omega⟩

/-! ## Preconditions the code does not check

Evaluated by the kernel on the extraction. In both, hooks `0 .. 256` are
the wheel's sentinels (all self-linked, as `wheel_init` leaves them) and
hook 258 is the caller's `expired` sentinel. -/

set_option maxRecDepth 1000000

/-- `n` self-linked hooks. -/
def freshHooks (n : Nat) : Array Link :=
  ((List.range n).map (fun i => ({ next := i.toUInt32, prev := i.toUInt32 } : Link))).toArray

/-- The first element of the list at sentinel `s` (`s` itself when the
list is empty). -/
def firstOf (links : Array Link) (s : Nat) : UInt32 := (links.getD s default).next

/-- **`wheel_add` needs `i < len(deadlines)`.** At tick 127, timer 257 is
armed for deadline 191 with an empty `deadlines` array: the extracted
write is dropped, so the stored deadline reads 0. The tick at 127 expires
nothing; the tick at 128 cascades the timer's level-1 slot, re-places it by
the stored deadline, and expires it — 63 ticks early. With a `deadlines`
entry (`wheel_run_spec`) it expires at tick 191. -/
theorem add_without_deadline_entry_fires_early :
    ((wheel_add #[{ now := 127, base := 0 }] (freshHooks 259) #[] 257 191 9).bind fun a =>
      (wheel_tick a.2.1 a.2.2.1 a.2.2.2 258 300).bind fun b =>
        (wheel_tick b.2.1 b.2.2.1 b.2.2.2 258 300).map fun c =>
          (firstOf b.2.2.1 258, firstOf c.2.2.1 258, (c.2.1.getD 0 default).now))
      = some (258, 257, 129) := by decide

/-- The same calls with a `deadlines` entry for the timer: nothing has
expired after the tick at 128. -/
theorem add_with_deadline_entry_waits :
    ((wheel_add #[{ now := 127, base := 0 }] (freshHooks 259) (Array.replicate 258 0) 257 191
        9).bind fun a =>
      (wheel_tick a.2.1 a.2.2.1 a.2.2.2 258 300).bind fun b =>
        (wheel_tick b.2.1 b.2.2.1 b.2.2.2 258 300).map fun c =>
          (firstOf b.2.2.1 258, firstOf c.2.2.1 258, (c.2.1.getD 0 default).now))
      = some (258, 258, 129) := by decide

/-- **`wheel_cancel` must not be given a wheel sentinel.** At tick 0,
timers 257 and 259 are armed for deadline 1 (level-0 slot 1, sentinel hook
1). `wheel_cancel` of hook 1 unlinks the sentinel: the two timers are left
linked to each other in a ring no slot reaches. The ticks at 0 and 1
expire nothing, and both timers are still linked. -/
theorem cancel_sentinel_strands_timers :
    ((wheel_add #[{ now := 0, base := 0 }] (freshHooks 260) (Array.replicate 260 0) 257 1
        9).bind fun a =>
      (wheel_add a.2.1 a.2.2.1 a.2.2.2 259 1 9).bind fun b =>
        (wheel_cancel b.2.2.1 1 9).bind fun c =>
          (wheel_tick b.2.1 c.2 b.2.2.2 258 300).bind fun d =>
            (wheel_tick d.2.1 d.2.2.1 d.2.2.2 258 300).map fun e =>
              (firstOf e.2.2.1 258, firstOf e.2.2.1 257, firstOf e.2.2.1 259,
                (e.2.1.getD 0 default).now))
      = some (258, 259, 257, 2) := by decide

end Oak.Stdlib.Intrusive.TimerWheel
