import Oak.Stdlib.CrdtWrapperRefinement

/-!
# Oak.Stdlib.CrdtMapCounterRefinement — the increment of the counter-valued map

Continues `CrdtWrapperRefinement.lean` over the same extraction:
`ormap_counter_event` of `stdlib/crdt_dots.oak`, the one mutator of the dot
store that is not a single `dots_assign` or `dots_clear`. It searches the
range of the map key for an entry of the actor, and then either inserts a
new entry at its sorted place (`dots_seek`, `dots_assign`), or clears the
actor's entry and inserts the entry holding the sum on the intermediate
state (`dots_clear`, `dots_seek`, `dots_assign`).

* **The model over packed keys** (`counterStore`, `counterStore_inc`). The
  model of `CrdtMapLaws.lean` keys an entry by
  `(map key, (actor, count))`; in the code the actor is the actor of the
  entry's dot and the count is the low 32 bits of its key. Two actors with
  equal counts share a key word, so the removed entry is identified by its
  index, not by a predicate on keys (`clear_one_mem`).
* **The search** (`counter_search_loop`): it stops at the first index of
  the range whose dot is of the actor, or at the end of the range.
* **Both success paths refine the model** (`ormap_counter_event_refines`,
  from `counter_event_new` and `counter_event_replace`). On a state
  `dots_valid` accepts, an actor of the vector with a sequence number left
  and a cloud without a dot of the actor: when the actor holds no entry of
  the key and a slot is free, `Ok`, the count grows by one and the state
  after denotes `OrMap.counterInc` with `amount`; when it holds one, the
  sum fits 32 bits and `dead` is not empty when recording, `Ok` — neither
  inner call fails — the count is unchanged and the state after denotes
  `OrMap.counterInc` with the sum. In both the state after satisfies
  `DotsChecked`.
* **The precondition the code does not check** (`OwnOnce`,
  `ormap_counter_event_two_own`): the actor holds at most one entry of the
  key. With two, the code replaces the first and keeps the second, where
  the model's increment leaves the actor one entry; the instance is
  kernel-checked.
* **The public forms** (`ormap_counter_inc_delta_eq`,
  `ormap_counter_inc_eq`) are `ormap_counter_event` with and without
  recording.

Not here: the error outcomes (`ShapeMismatch`, `ActorOutOfRange`,
`Overflow`, `Full`) and their frames, the entry recorded in `dead`, the
delta-mutator law for `ormap_counter_inc_delta`, and `ormap_counter_value`.
-/

namespace Oak.Stdlib.Crdt

namespace WrapperRefinement

open Oak.Stdlib.Crdt.MergeRefinement
open Oak.Stdlib.Crdt.MutatorRefinement
open Oak.Stdlib.Crdt.DotsMutatorRefinement
open Oak.Stdlib.Crdt.DotsAssignRefinement

/-! ## The model of the counter-valued map over packed keys -/

/-- The counter-valued map a store of packed keys denotes: the model's
store over `(map key, (actor, count))`. The actor of an entry is the actor
of its dot; the count is the low 32 bits of its key. -/
def counterStore (s : DotStore UInt64) : DotStore (UInt32 × (Nat × Nat)) where
  entries := fun e => ∃ c : UInt32, e.1.2 = (e.2.1, c.toNat) ∧ s.entries (ormapKey e.1.1 c, e.2)
  ctx := s.ctx

/-- Inserting the entry `(k, T)` under a dot of `actor` into a store `S'`
that is `S` without the entries of `actor` under `k` is the model's
increment of `S`. -/
theorem counterStore_inc (S S' : DotStore UInt64) (k : UInt32) (actor : Nat) (T : UInt32)
    (dot : Dot) (hdot : dot.1 = actor) (hctx : ∀ d, S'.ctx d ↔ S.ctx d)
    (hent : ∀ k' c d, S'.entries (ormapKey k' c, d) ↔
      (S.entries (ormapKey k' c, d) ∧ ¬ (k' = k ∧ d.1 = actor))) :
    counterStore (DotStore.assign S' (fun _ => False) (ormapKey k T) dot) =
      OrMap.counterInc (counterStore S) k actor T.toNat dot := by
  apply DotStore.ext
  · rintro ⟨⟨k', a, n⟩, d⟩
    show (∃ c : UInt32, (a, n) = (d.1, c.toNat) ∧
        ((ormapKey k' c, d) = (ormapKey k T, dot) ∨ (S'.entries (ormapKey k' c, d) ∧ ¬ False))) ↔
      (((k', a, n), d) = ((k, actor, T.toNat), dot) ∨
        ((∃ c : UInt32, (a, n) = (d.1, c.toNat) ∧ S.entries (ormapKey k' c, d)) ∧
          ¬ (k' = k ∧ a = actor)))
    constructor
    · rintro ⟨c, hc, h | ⟨h, _⟩⟩
      · left
        obtain ⟨hk, hd⟩ := Prod.mk.inj h
        obtain ⟨h1, h2⟩ := ormapKey_inj k' k c T hk
        obtain ⟨ha, hn⟩ := Prod.mk.inj hc
        rw [ha, hn, h1, h2, hd, hdot]
      · right
        have h' := (hent k' c d).mp h
        exact ⟨⟨c, hc, h'.1⟩, fun hx => h'.2 ⟨hx.1, (Prod.mk.inj hc).1.symm.trans hx.2⟩⟩
    · rintro (h | ⟨⟨c, hc, h⟩, hn⟩)
      · have h1 := Prod.mk.inj h
        have h2 := Prod.mk.inj h1.1
        refine ⟨T, ?_, Or.inl ?_⟩
        · rw [h2.2, h1.2, hdot]
        · rw [h2.1, h1.2]
      · exact ⟨c, hc, Or.inr ⟨(hent k' c d).mpr
          ⟨h, fun hx => hn ⟨hx.1, (Prod.mk.inj hc).1.trans hx.2⟩⟩, fun hf => hf⟩⟩
  · intro d
    show (d = dot ∨ S'.ctx d) ↔ (d = dot ∨ S.ctx d)
    rw [hctx]

/-- Removing one index of a sorted prefix removes exactly that entry. -/
theorem clear_one_mem (entries : Array Dotted) (n a : Nat) (hn : n ≤ entries.size) (ha : a < n)
    (hs : EntriesSorted (entries.toList.take n)) (e : Dotted) :
    e ∈ (entries.toList.take n).take a ++ (entries.toList.take n).drop (a + 1) ↔
      e ∈ entries.toList.take n ∧ e ≠ entries.getD a default := by
  have hsplit := take_split_at entries n a hn ha
  have hs' : EntriesSorted ((entries.toList.take n).take a ++
      entries.getD a default :: (entries.toList.take n).drop (a + 1)) := by
    rw [← hsplit]; exact hs
  have hf := filter_ne_mid _ _ _ hs'
  rw [← hsplit] at hf
  rw [← hf, List.mem_filter]
  simp

/-! ## The search of `ormap_counter_event` -/

/-- The scan for the actor's entry: it stops at the first index of
`[at_, hi)` whose dot is of `actor`, or at `hi`. -/
theorem counter_search_loop (entries : Array Dotted) (actor lo hi : UInt32) (fuel : Nat) :
    ∀ (at_ : UInt32), at_.toNat ≤ hi.toNat → hi.toNat - at_.toNat < fuel →
    ∃ at', ormap_counter_event.loop1 entries actor ⟨lo, hi⟩ at_ fuel = some at' ∧
      at_.toNat ≤ at'.toNat ∧ at'.toNat ≤ hi.toNat ∧
      (∀ p, at_.toNat ≤ p → p < at'.toNat → dotActor (entries.getD p default).dot ≠ actor) ∧
      (at'.toNat < hi.toNat → dotActor (entries.getD at'.toNat default).dot = actor) := by
  induction fuel with
  | zero => intro at_ _ hf; omega
  | succ fuel ih =>
    intro at_ hle hf
    unfold ormap_counter_event.loop1
    by_cases hlt : at_.toNat < hi.toNat
    · have hc : decide (at_ < hi) = true := decide_eq_true (UInt32.lt_iff_toNat_lt.mpr hlt)
      simp only [hc, ↓reduceIte, dot_actor_eq, Option.bind_eq_bind, Option.bind_some,
        Option.pure_def]
      by_cases hact : dotActor (entries.getD at_.toNat default).dot = actor
      · have hb : (dotActor (entries.getD at_.toNat default).dot != actor) = false := by
          rw [hact]; exact bne_self_eq_false _
        simp only [hb, Bool.false_eq_true, ↓reduceIte]
        exact ⟨at_, rfl, Nat.le_refl _, hle, fun p h1 h2 => by omega, fun _ => hact⟩
      · have hb : (dotActor (entries.getD at_.toNat default).dot != actor) = true :=
          bne_iff_ne.mpr hact
        simp only [hb, ↓reduceIte]
        have h1 := toNat_succ at_ (by have := hi.toNat_lt; omega)
        obtain ⟨at', heq, h2, h3, h4, h5⟩ := ih (at_ + 1) (by omega) (by omega)
        refine ⟨at', heq, by omega, h3, fun p hp1 hp2 => ?_, h5⟩
        by_cases hp : p = at_.toNat
        · rw [hp]; exact hact
        · exact h4 p (by omega) hp2
    · have hc : decide (at_ < hi) = false :=
        decide_eq_false (fun h => hlt (UInt32.lt_iff_toNat_lt.mp h))
      simp only [hc, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind, Option.bind_some,
        Option.pure_def]
      exact ⟨at_, rfl, Nat.le_refl _, hle, fun p h1 h2 => by omega, fun h => by omega⟩

/-! ## Inserting the new entry at its place -/

theorem dot_pack_next (vv : Array UInt64) (actor : UInt32) (fuel : Nat) :
    dot_pack actor (vv.getD actor.toNat 0 + 1) fuel = some (nextDot vv actor) := rfl

/-- `dots_seek` followed by `dots_assign` at the place it returns, for an
entry under the actor's next dot: with a free slot the call is `Ok`, the
entry is inserted without removing any, and the state after is checked and
denotes an `assign` that drops nothing. -/
theorem counter_insert (ent : Array Dotted) (n : UInt32) (vv : Array UInt64) (cl : List UInt64)
    (actor : UInt32) (key : UInt64) (dead : Array Dotted) (record : Bool)
    (hsz : ent.size < 2 ^ 32) (hd : dead.size < 2 ^ 32) (hn : n.toNat ≤ ent.size)
    (c : DotsChecked (liveOf ent n vv cl))
    (ha : actor.toNat < vv.size) (hv : vv.getD actor.toNat 0 < DOT_SEQ_MAX)
    (hroom : n.toNat < ent.size) (hcloud : ∀ d, d ∈ cl → dotActor d ≠ actor)
    (fuel : Nat) (hf : n.toNat + 1 < fuel) :
    ∃ to out out_dead,
      dots_seek ent n ⟨key, nextDot vv actor⟩ fuel = some (to, ent) ∧
      dots_assign ent n vv actor key to to dead record fuel =
        some (.Ok ⟨n + 1, ⟨key, nextDot vv actor⟩, true, 0⟩, out,
          vv.setIfInBounds actor.toNat (vv.getD actor.toNat 0 + 1), out_dead) ∧
      out.size = ent.size ∧ out_dead.size = dead.size ∧
      liveOf out (n + 1) (vv.setIfInBounds actor.toNat (vv.getD actor.toNat 0 + 1)) cl =
        assignState (liveOf ent n vv cl) to.toNat to.toNat actor key ∧
      DotsChecked (assignState (liveOf ent n vv cl) to.toNat to.toNat actor key) ∧
      dotsOf (assignState (liveOf ent n vv cl) to.toNat to.toNat actor key) =
        DotStore.assign (dotsOf (liveOf ent n vv cl)) (fun _ => False) key
          (dotOf (nextDot vv actor)) := by
  obtain ⟨to, hseek, hto, sb, sa⟩ := dots_seek_spec ent n hsz hn c.1.entries_sorted
    ⟨key, nextDot vv actor⟩ fuel (by omega)
  have hfresh := nextDot_fresh (liveOf ent n vv cl) c.1 actor hv ha
  have hbelow : ∀ e, e ∈ (liveOf ent n vv cl).entries.take to.toNat →
      dottedLess e ⟨key, nextDot vv actor⟩ = true := by
    intro e he'
    rw [List.take_take, Nat.min_eq_left hto] at he'
    obtain ⟨p, hp, rfl⟩ := (mem_take_iff ent default to.toNat (by omega) e).mp he'
    exact sb p hp
  have habove : ∀ e, e ∈ (liveOf ent n vv cl).entries.drop to.toNat →
      dottedLess ⟨key, nextDot vv actor⟩ e = true := by
    intro e he'
    have hmem : e ∈ (liveOf ent n vv cl).entries := List.mem_of_mem_drop he'
    rw [List.drop_take] at he'
    obtain ⟨p, hp1, hp2, rfl⟩ := (mem_slice_iff ent default to.toNat n.toNat hn e).mp he'
    apply Classical.byContradiction
    intro hnot
    have heq := dottedLess_total _ _ (sa p hp1 hp2) hnot
    have hctx := (c.2 _ hmem).2.2
    rw [heq] at hctx
    exact hfresh ((dotsOf_ctx _ _).mpr hctx)
  have hroom' : ¬ AssignFull ent dead n to to record := by
    unfold AssignFull
    rintro (⟨_, h⟩ | ⟨_, h⟩) <;> omega
  obtain ⟨out, out_dead, heq, hosz, hdsz, hlive, hchk, hmodel, _⟩ :=
    dots_assign_refines ent n vv cl actor key to to dead record (fun _ => False) hsz hd
      (Nat.le_refl _) hto hn c ha hv hroom' hbelow habove (fun _ _ h => h)
      (fun e h => by rw [Nat.sub_self, List.take_zero] at h; cases h) (fun _ _ h => h) hcloud fuel hf
  have h1 : n + 1 - (to - to) = n + 1 := by bv_decide (config := { timeout := 120 })
  have h2 : (if record then to - to else (0 : UInt32)) = 0 := by
    have : to - to = 0 := by bv_decide (config := { timeout := 120 })
    rw [this]; cases record <;> rfl
  rw [h1] at heq hlive
  rw [h2] at heq
  exact ⟨to, out, out_dead, hseek, heq, hosz, hdsz, hlive, hchk, hmodel⟩

/-- `dots_clear` leaves `clearState`, checked: `dots_clear_refines` without
a statement about which keys the range holds. -/
theorem dots_clear_state (entries : Array Dotted) (count : UInt32) (vv : Array UInt64)
    (cl : List UInt64) (lo hi : UInt32) (dead : Array Dotted) (record : Bool)
    (he : entries.size < 2 ^ 32) (hd : dead.size < 2 ^ 32)
    (hlo : lo.toNat ≤ hi.toNat) (hhi : hi.toNat ≤ count.toNat) (hcount : count.toNat ≤ entries.size)
    (c : DotsChecked (liveOf entries count vv cl))
    (hroom : ¬ (record = true ∧ dead.size < hi.toNat - lo.toNat))
    (fuel : Nat) (hf : count.toNat + 1 < fuel) :
    ∃ out out_dead,
      dots_clear entries count lo hi dead record fuel =
        some (.Ok ⟨count - (hi - lo), ⟨0, 0⟩, false, if record then hi - lo else 0⟩, out, out_dead) ∧
      out.size = entries.size ∧ out_dead.size = dead.size ∧
      liveOf out (count - (hi - lo)) vv cl = clearState (liveOf entries count vv cl) lo.toNat hi.toNat ∧
      DotsChecked (clearState (liveOf entries count vv cl) lo.toNat hi.toNat) := by
  obtain ⟨out, out_dead, heq, hcnt, _, hosz, htake, _, hdsz, _, _⟩ :=
    (dots_clear_spec entries count lo hi dead record he hd hlo hhi hcount fuel hf).2 hroom
  refine ⟨out, out_dead, heq, hosz, hdsz, ?_, clearState_checked _ _ _ c hlo⟩
  simp only [liveOf, clearState, hcnt, htake]
  rw [clear_live_eq _ _ _ _ hlo hhi]

/-! ## `ormap_counter_event` -/

/-- The checks of `ormap_counter_event` on the actor pass for an actor of a
valid vector. -/
theorem actor_ok (vv : Array UInt64) (actor : UInt32) (ha : actor.toNat < vv.size)
    (hvs : vv.size ≤ 65536) :
    (decide (actor >= vv.size.toUInt32) || decide (actor >= DOT_ACTOR_LIMIT)) = false := by
  rw [Bool.or_eq_false_iff]
  constructor <;> apply decide_eq_false
  · show ¬ vv.size.toUInt32 ≤ actor
    rw [UInt32.le_iff_toNat_le, size_toUInt32 vv (by omega)]; omega
  · show ¬ DOT_ACTOR_LIMIT ≤ actor
    rw [UInt32.le_iff_toNat_le]
    show ¬ 65536 ≤ actor.toNat
    omega

theorem amount_fits (amount : UInt32) : ¬ ORMAP_LOW < amount.toUInt64 := by
  unfold ORMAP_LOW
  bv_decide (config := { timeout := 120 })

theorem total_key (k : UInt32) (total : UInt64) (h : ¬ ORMAP_LOW < total) :
    k.toUInt64 <<< 32 ||| total = ormapKey k total.toUInt32 := by
  unfold ORMAP_LOW at h
  unfold ormapKey
  bv_decide (config := { timeout := 120 })

/-- An entry of the denoted store is a live entry. -/
theorem dotsOf_entry (s : DotsState) (key : UInt64) (d : Dot) (h : (dotsOf s).entries (key, d)) :
    ∃ x, x ∈ s.entries ∧ x.key = key ∧ dotOf x.dot = d := by
  obtain ⟨x, hx, hxe⟩ := h
  exact ⟨x, hx, (Prod.mk.inj hxe).1, (Prod.mk.inj hxe).2⟩

/-- **The increment when the actor holds no entry of the key.** With a
free slot: `Ok`, the entry `(k, amount)` under the actor's next dot is
inserted at its sorted place, and the state after denotes the model's
`counterInc` with `amount` as the actor's count. -/
theorem counter_event_new (entries : Array Dotted) (count : UInt32) (vv : Array UInt64)
    (cl : List UInt64) (actor k amount : UInt32) (dead : Array Dotted) (record : Bool)
    (lo hi : UInt32) (fuel : Nat)
    (he : entries.size < 2 ^ 32) (hd : dead.size < 2 ^ 32) (hcount : count.toNat ≤ entries.size)
    (c : DotsChecked (liveOf entries count vv cl))
    (ha : actor.toNat < vv.size) (hv : vv.getD actor.toNat 0 < DOT_SEQ_MAX)
    (hroom : count.toNat < entries.size) (hcloud : ∀ d, d ∈ cl → dotActor d ≠ actor)
    (hspan : ormap_span entries count k fuel = some (⟨lo, hi⟩, entries))
    (hsearch : ormap_counter_event.loop1 entries actor ⟨lo, hi⟩ lo fuel = some hi)
    (hnone : ∀ x, x ∈ entries.toList.take count.toNat → x.key >>> 32 = k.toUInt64 →
      dotActor x.dot ≠ actor)
    (hf : count.toNat + 1 < fuel) :
    ∃ (to : UInt32) (out out_dead : Array Dotted),
      ormap_counter_event entries count vv actor k amount dead record fuel =
        some (.Ok ⟨count + 1, ⟨ormapKey k amount, nextDot vv actor⟩, true, 0⟩, out,
          vv.setIfInBounds actor.toNat (vv.getD actor.toNat 0 + 1), out_dead) ∧
      liveOf out (count + 1) (vv.setIfInBounds actor.toNat (vv.getD actor.toNat 0 + 1)) cl =
        assignState (liveOf entries count vv cl) to.toNat to.toNat actor (ormapKey k amount) ∧
      DotsChecked
        (assignState (liveOf entries count vv cl) to.toNat to.toNat actor (ormapKey k amount)) ∧
      counterStore (dotsOf
          (assignState (liveOf entries count vv cl) to.toNat to.toNat actor (ormapKey k amount))) =
        OrMap.counterInc (counterStore (dotsOf (liveOf entries count vv cl))) k actor.toNat
          amount.toNat (dotOf (nextDot vv actor)) := by
  have hact : actor.toNat < 65536 := Nat.lt_of_lt_of_le ha c.1.actors
  obtain ⟨to, out, out_dead, hseek, heq, _, _, hlive, hchk, hmodel⟩ :=
    counter_insert entries count vv cl actor (ormapKey k amount) dead record he hd hcount c ha hv
      hroom hcloud fuel hf
  refine ⟨to, out, out_dead, ?_, hlive, hchk, ?_⟩
  · have hlt : decide (hi < hi) = false := decide_eq_false (UInt32.lt_irrefl hi)
    have hov : (decide (vv.getD actor.toNat 0 >= DOT_SEQ_MAX) ||
        decide (amount.toUInt64 > ORMAP_LOW)) = false := by
      rw [Bool.or_eq_false_iff]
      exact ⟨decide_eq_false (UInt64.not_le.mpr hv), decide_eq_false (amount_fits amount)⟩
    have hkey : k.toUInt64 <<< 32 ||| amount.toUInt64 = ormapKey k amount := rfl
    unfold ormap_counter_event
    simp only [shape_ok entries count he hcount, actor_ok vv actor ha c.1.actors, hspan, hsearch,
      hlt, hov, dot_pack_next, hkey, beq_self_eq_true, hseek, heq, Bool.false_eq_true, ↓reduceIte,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  · rw [hmodel]
    refine counterStore_inc _ _ k actor.toNat amount _
      (congrArg UInt32.toNat (nextDot_fields vv actor hact hv).1) (fun _ => Iff.rfl) ?_
    intro k' cnt d
    refine ⟨fun h => ⟨h, fun hx => ?_⟩, fun h => h.1⟩
    obtain ⟨x, hx1, hx2, hx3⟩ := dotsOf_entry _ _ _ h
    refine hnone x hx1 ?_ (UInt32.toNat.inj ?_)
    · rw [hx2, hx.1]; exact (ormapKey_shift k k cnt).mpr rfl
    · rw [← hx.2, ← hx3]; rfl

/-- **The increment when the actor holds an entry of the key**, at index
`at_`, and no other. With a count that fits 32 bits and, when recording,
a non-empty `dead`: `Ok` — neither inner call fails — the old entry is
removed and the entry with the sum under the actor's next dot is inserted
at its sorted place, the count is unchanged, and the state after denotes
the model's `counterInc` with the sum as the actor's count. -/
theorem counter_event_replace (entries : Array Dotted) (count : UInt32) (vv : Array UInt64)
    (cl : List UInt64) (actor k amount : UInt32) (dead : Array Dotted) (record : Bool)
    (lo hi at_ : UInt32) (fuel : Nat)
    (he : entries.size < 2 ^ 32) (hd : dead.size < 2 ^ 32) (hcount : count.toNat ≤ entries.size)
    (c : DotsChecked (liveOf entries count vv cl))
    (ha : actor.toNat < vv.size) (hv : vv.getD actor.toNat 0 < DOT_SEQ_MAX)
    (hcloud : ∀ d, d ∈ cl → dotActor d ≠ actor)
    (hspan : ormap_span entries count k fuel = some (⟨lo, hi⟩, entries))
    (hsearch : ormap_counter_event.loop1 entries actor ⟨lo, hi⟩ lo fuel = some at_)
    (hat : at_.toNat < hi.toNat) (hhi : hi.toNat ≤ count.toNat)
    (hk : (entries.getD at_.toNat default).key >>> 32 = k.toUInt64)
    (hactor : dotActor (entries.getD at_.toNat default).dot = actor)
    (htotal : amount.toNat + ((entries.getD at_.toNat default).key &&& ORMAP_LOW).toNat < 2 ^ 32)
    (hdead : ¬ (record = true ∧ dead.size = 0))
    (hone : ∀ x, x ∈ entries.toList.take count.toNat → x.key >>> 32 = k.toUInt64 →
      dotActor x.dot = actor → x = entries.getD at_.toNat default)
    (hf : count.toNat + 1 < fuel) :
    ∃ (T to : UInt32) (out out_dead : Array Dotted),
      T.toNat = amount.toNat + ((entries.getD at_.toNat default).key &&& ORMAP_LOW).toNat ∧
      ormap_counter_event entries count vv actor k amount dead record fuel =
        some (.Ok ⟨count, ⟨ormapKey k T, nextDot vv actor⟩, true, if record then 1 else 0⟩, out,
          vv.setIfInBounds actor.toNat (vv.getD actor.toNat 0 + 1), out_dead) ∧
      liveOf out count (vv.setIfInBounds actor.toNat (vv.getD actor.toNat 0 + 1)) cl =
        assignState (clearState (liveOf entries count vv cl) at_.toNat (at_.toNat + 1))
          to.toNat to.toNat actor (ormapKey k T) ∧
      DotsChecked (assignState (clearState (liveOf entries count vv cl) at_.toNat (at_.toNat + 1))
          to.toNat to.toNat actor (ormapKey k T)) ∧
      counterStore (dotsOf
          (assignState (clearState (liveOf entries count vv cl) at_.toNat (at_.toNat + 1))
            to.toNat to.toNat actor (ormapKey k T))) =
        OrMap.counterInc (counterStore (dotsOf (liveOf entries count vv cl))) k actor.toNat
          T.toNat (dotOf (nextDot vv actor)) := by
  have hact : actor.toNat < 65536 := Nat.lt_of_lt_of_le ha c.1.actors
  have hs1 := toNat_succ at_ (by omega)
  have hlow : ORMAP_LOW.toNat = 4294967295 := rfl
  have hamt : amount.toUInt64.toNat = amount.toNat := UInt32.toNat_toUInt64 amount
  have htn : (amount.toUInt64 + ((entries.getD at_.toNat default).key &&& ORMAP_LOW)).toNat =
      amount.toNat + ((entries.getD at_.toNat default).key &&& ORMAP_LOW).toNat := by
    rw [UInt64.toNat_add, hamt]
    exact Nat.mod_eq_of_lt (by omega)
  have hfit : ¬ ORMAP_LOW < amount.toUInt64 + ((entries.getD at_.toNat default).key &&& ORMAP_LOW) := by
    rw [UInt64.lt_iff_toNat_lt, htn, hlow]; omega
  have hkey := total_key k _ hfit
  have hT : (amount.toUInt64 + ((entries.getD at_.toNat default).key &&& ORMAP_LOW)).toUInt32.toNat =
      amount.toNat + ((entries.getD at_.toNat default).key &&& ORMAP_LOW).toNat := by
    rw [UInt64.toNat_toUInt32, htn]
    exact Nat.mod_eq_of_lt htotal
  -- the clear of the old entry
  obtain ⟨out1, dead1, heqc, hosz1, hdsz1, hlive1, hchk1⟩ :=
    dots_clear_state entries count vv cl at_ (at_ + 1) dead record he hd (by omega) (by omega) hcount
      c (fun h => hdead ⟨h.1, by omega⟩) fuel hf
  have hone1 : at_ + 1 - at_ = 1 := by bv_decide (config := { timeout := 120 })
  rw [hone1] at heqc hlive1
  rw [hs1] at hlive1 hchk1
  have hcm : (count - 1).toNat = count.toNat - 1 :=
    UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by show 1 ≤ count.toNat; omega))
  have c1 : DotsChecked (liveOf out1 (count - 1) vv cl) := by rw [hlive1]; exact hchk1
  -- the insertion of the new one
  obtain ⟨to, out, out_dead, hseek, heq, _, _, hlive, hchk, hmodel⟩ :=
    counter_insert out1 (count - 1) vv cl actor
      (ormapKey k (amount.toUInt64 + ((entries.getD at_.toNat default).key &&& ORMAP_LOW)).toUInt32)
      dead1 false (by omega) (by omega) (by omega) c1 ha hv (by omega) hcloud fuel (by omega)
  have hcnt : count - 1 + 1 = count := by bv_decide (config := { timeout := 120 })
  rw [hcnt] at heq hlive
  rw [hlive1] at hlive hchk hmodel
  refine ⟨_, to, out, out_dead, hT, ?_, hlive, hchk, ?_⟩
  · have hlt : decide (at_ < hi) = true := decide_eq_true (UInt32.lt_iff_toNat_lt.mpr hat)
    have hov : (decide (vv.getD actor.toNat 0 >= DOT_SEQ_MAX) ||
        decide (amount.toUInt64 + ((entries.getD at_.toNat default).key &&& ORMAP_LOW) >
          ORMAP_LOW)) = false := by
      rw [Bool.or_eq_false_iff]
      exact ⟨decide_eq_false (UInt64.not_le.mpr hv), decide_eq_false hfit⟩
    have hne : (at_ == hi) = false := by
      rw [Bool.eq_false_iff]; intro h
      rw [beq_iff_eq.mp h] at hat; omega
    have hfull : (record && (dead.size.toUInt32 == 0)) = false := by
      rw [Bool.eq_false_iff]; intro h
      rw [Bool.and_eq_true, beq_iff_eq] at h
      have := size_toUInt32 dead hd
      rw [h.2] at this
      exact hdead ⟨h.1, this.symm⟩
    unfold ormap_counter_event
    simp only [shape_ok entries count he hcount, actor_ok vv actor ha c.1.actors, hspan, hsearch,
      hlt, hov, dot_pack_next, hkey, hne, hfull, heqc, hseek, heq, Bool.false_eq_true, ↓reduceIte,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  · rw [hmodel]
    refine counterStore_inc _ _ k actor.toNat _ _
      (congrArg UInt32.toNat (nextDot_fields vv actor hact hv).1) (fun _ => Iff.rfl) ?_
    intro k' cnt d
    constructor
    · intro h
      obtain ⟨x, hx1, hx2, hx3⟩ := dotsOf_entry _ _ _ h
      obtain ⟨hx4, hx5⟩ := (clear_one_mem entries count.toNat at_.toNat hcount (by omega)
        c.1.entries_sorted x).mp hx1
      refine ⟨⟨x, hx4, by rw [hx2, hx3]⟩, fun hx => hx5 (hone x hx4 ?_ (UInt32.toNat.inj ?_))⟩
      · rw [hx2, hx.1]; exact (ormapKey_shift k k cnt).mpr rfl
      · rw [← hx.2, ← hx3]; rfl
    · rintro ⟨h, hn⟩
      obtain ⟨x, hx1, hx2, hx3⟩ := dotsOf_entry _ _ _ h
      refine ⟨x, (clear_one_mem entries count.toNat at_.toNat hcount (by omega)
        c.1.entries_sorted x).mpr ⟨hx1, fun hx => hn ⟨?_, ?_⟩⟩, by rw [hx2, hx3]⟩
      · have hsh : ormapKey k' cnt >>> 32 = k.toUInt64 := by rw [← hx2, hx]; exact hk
        exact (ormapKey_shift k' k cnt).mp hsh
      · rw [← hx3, hx]
        exact congrArg UInt32.toNat hactor

/-! ## The whole function -/

/-- The actor holds at most one live entry under map key `k`. The code
does not check this. It is not proved here for any class of reachable
states: the expected argument is that a replica applying its own
increments in order keeps it (each increment replaces its entry), while a
replica that receives an actor's deltas out of causal order can hold two
entries of that actor. -/
def OwnOnce (entries : Array Dotted) (count : UInt32) (k actor : UInt32) : Prop :=
  ∀ x y, x ∈ entries.toList.take count.toNat → y ∈ entries.toList.take count.toNat →
    x.key >>> 32 = k.toUInt64 → y.key >>> 32 = k.toUInt64 →
    dotActor x.dot = actor → dotActor y.dot = actor → x = y

/-- The range of a map key, by index. -/
theorem map_range_index (entries : Array Dotted) (count k lo hi : UInt32)
    (hcount : count.toNat ≤ entries.size) (hr : MapRange entries count k lo hi) (p : Nat)
    (hp : p < count.toNat) :
    (entries.getD p default).key >>> 32 = k.toUInt64 ↔ lo.toNat ≤ p ∧ p < hi.toNat := by
  obtain ⟨h1, h2, r1, r2, r3⟩ := hr
  constructor
  · intro hk
    refine ⟨?_, ?_⟩
    · apply Classical.byContradiction
      intro hlt
      have := r1 (entries.getD p default) (by
        rw [List.take_take, Nat.min_eq_left (by omega)]
        exact (mem_take_iff entries default lo.toNat (by omega) _).mpr ⟨p, by omega, rfl⟩)
      rw [hk] at this
      exact UInt64.lt_irrefl _ this
    · apply Classical.byContradiction
      intro hge
      have := r3 (entries.getD p default) (by
        rw [List.drop_take]
        exact (mem_slice_iff entries default hi.toNat count.toNat hcount _).mpr
          ⟨p, by omega, hp, rfl⟩)
      rw [hk] at this
      exact UInt64.lt_irrefl _ this
  · rintro ⟨hp1, hp2⟩
    exact r2 _ (by
      rw [← removed_eq _ _ _ count.toNat h2]
      exact (mem_slice_iff entries default lo.toNat hi.toNat (by omega) _).mpr ⟨p, hp1, hp2, rfl⟩)

/-- **`ormap_counter_event` refines the model's increment.** On a state
`dots_valid` accepts in which `actor` holds at most one entry of `k`
(`OwnOnce`), an actor of the vector with a sequence number left and a
cloud without a dot of `actor`: `ormap_span` returns the range `[lo, hi)`
of `k` and the scan stops at `at_`, the first index of the range whose dot
is of `actor`, or at `hi`.

* `at_ = hi`, the actor holds no entry of `k`: with a free slot the call is
  `Ok`, the count grows by one, and the state after denotes `counterInc`
  with `amount` as the actor's count.
* `at_ < hi`: when the sum of `amount` and the entry's count fits 32 bits
  and `dead` is not empty when recording, the call is `Ok`, the count is
  unchanged, and the state after denotes `counterInc` with the sum.

In both the state after satisfies `DotsChecked`. -/
theorem ormap_counter_event_refines (entries : Array Dotted) (count : UInt32) (vv : Array UInt64)
    (cl : List UInt64) (actor k amount : UInt32) (dead : Array Dotted) (record : Bool)
    (he : entries.size < 2 ^ 32) (hd : dead.size < 2 ^ 32) (hcount : count.toNat ≤ entries.size)
    (c : DotsChecked (liveOf entries count vv cl))
    (ha : actor.toNat < vv.size) (hv : vv.getD actor.toNat 0 < DOT_SEQ_MAX)
    (hcloud : ∀ d, d ∈ cl → dotActor d ≠ actor) (hone : OwnOnce entries count k actor)
    (fuel : Nat) (hf : count.toNat + 1 < fuel) :
    ∃ lo hi at_ : UInt32, MapRange entries count k lo hi ∧ lo.toNat ≤ at_.toNat ∧ at_.toNat ≤ hi.toNat ∧
      (∀ p, lo.toNat ≤ p → p < at_.toNat → dotActor (entries.getD p default).dot ≠ actor) ∧
      (at_.toNat = hi.toNat → count.toNat < entries.size →
        ∃ (to : UInt32) (out out_dead : Array Dotted),
          ormap_counter_event entries count vv actor k amount dead record fuel =
            some (.Ok ⟨count + 1, ⟨ormapKey k amount, nextDot vv actor⟩, true, 0⟩, out,
              vv.setIfInBounds actor.toNat (vv.getD actor.toNat 0 + 1), out_dead) ∧
          liveOf out (count + 1) (vv.setIfInBounds actor.toNat (vv.getD actor.toNat 0 + 1)) cl =
            assignState (liveOf entries count vv cl) to.toNat to.toNat actor (ormapKey k amount) ∧
          DotsChecked
            (assignState (liveOf entries count vv cl) to.toNat to.toNat actor (ormapKey k amount)) ∧
          counterStore (dotsOf
              (assignState (liveOf entries count vv cl) to.toNat to.toNat actor
                (ormapKey k amount))) =
            OrMap.counterInc (counterStore (dotsOf (liveOf entries count vv cl))) k actor.toNat
              amount.toNat (dotOf (nextDot vv actor))) ∧
      (at_.toNat < hi.toNat →
        dotActor (entries.getD at_.toNat default).dot = actor ∧
        (amount.toNat + ((entries.getD at_.toNat default).key &&& ORMAP_LOW).toNat < 2 ^ 32 →
          ¬ (record = true ∧ dead.size = 0) →
          ∃ (T to : UInt32) (out out_dead : Array Dotted),
            T.toNat = amount.toNat + ((entries.getD at_.toNat default).key &&& ORMAP_LOW).toNat ∧
            ormap_counter_event entries count vv actor k amount dead record fuel =
              some (.Ok ⟨count, ⟨ormapKey k T, nextDot vv actor⟩, true, if record then 1 else 0⟩,
                out, vv.setIfInBounds actor.toNat (vv.getD actor.toNat 0 + 1), out_dead) ∧
            liveOf out count (vv.setIfInBounds actor.toNat (vv.getD actor.toNat 0 + 1)) cl =
              assignState (clearState (liveOf entries count vv cl) at_.toNat (at_.toNat + 1))
                to.toNat to.toNat actor (ormapKey k T) ∧
            DotsChecked
              (assignState (clearState (liveOf entries count vv cl) at_.toNat (at_.toNat + 1))
                to.toNat to.toNat actor (ormapKey k T)) ∧
            counterStore (dotsOf
                (assignState (clearState (liveOf entries count vv cl) at_.toNat (at_.toNat + 1))
                  to.toNat to.toNat actor (ormapKey k T))) =
              OrMap.counterInc (counterStore (dotsOf (liveOf entries count vv cl))) k actor.toNat
                T.toNat (dotOf (nextDot vv actor)))) := by
  obtain ⟨lo, hi, hspan, hr⟩ :=
    ormap_span_spec entries count k hcount c.1.entries_sorted fuel (by omega)
  have hr1 := hr.1
  have hr2 := hr.2.1
  obtain ⟨at_, hsearch, a1, a2, a3, a4⟩ :=
    counter_search_loop entries actor lo hi fuel lo hr1 (by omega)
  refine ⟨lo, hi, at_, hr, a1, a2, a3, ?_, ?_⟩
  · intro hat hroom
    have hah : at_ = hi := UInt32.toNat.inj hat
    rw [hah] at hsearch
    refine counter_event_new entries count vv cl actor k amount dead record lo hi fuel he hd hcount
      c ha hv hroom hcloud hspan hsearch ?_ hf
    intro x hx hk hact
    obtain ⟨p, hp, rfl⟩ := (mem_take_iff entries default count.toNat hcount x).mp hx
    have hidx := (map_range_index entries count k lo hi hcount hr p hp).mp hk
    exact a3 p hidx.1 (by omega) hact
  · intro hat
    refine ⟨a4 hat, fun htotal hdead => ?_⟩
    have hkold := (map_range_index entries count k lo hi hcount hr at_.toNat (by omega)).mpr
      ⟨a1, hat⟩
    exact counter_event_replace entries count vv cl actor k amount dead record lo hi at_ fuel he hd
      hcount c ha hv hcloud hspan hsearch hat hr2 hkold (a4 hat) htotal hdead
      (fun x hx hk hact => hone x _ hx
        ((mem_take_iff entries default count.toNat hcount _).mpr ⟨at_.toNat, by omega, rfl⟩)
        hk hkold hact (a4 hat)) hf

/-! ### The public forms -/

theorem ormap_counter_inc_delta_eq (entries : Array Dotted) (count : UInt32) (vv : Array UInt64)
    (actor k amount : UInt32) (dead : Array Dotted) (fuel : Nat) :
    ormap_counter_inc_delta entries count vv actor k amount dead fuel =
      ormap_counter_event entries count vv actor k amount dead true fuel := by
  unfold ormap_counter_inc_delta
  simp only [Option.bind_eq_bind, Option.pure_def]
  cases ormap_counter_event entries count vv actor k amount dead true fuel <;> rfl

theorem ormap_counter_inc_eq (entries : Array Dotted) (count : UInt32) (vv : Array UInt64)
    (actor k amount : UInt32) (fuel : Nat) :
    ormap_counter_inc entries count vv actor k amount fuel =
      (ormap_counter_event entries count vv actor k amount (Array.replicate 1 default) false
        fuel).map (fun r => (deltaCount r.1, r.2.1, r.2.2.1)) := by
  unfold ormap_counter_inc
  simp only [Option.bind_eq_bind, Option.pure_def, delta_count]
  cases ormap_counter_event entries count vv actor k amount (Array.replicate 1 default) false
      fuel with
  | none => rfl
  | some r => obtain ⟨r1, e, v, s⟩ := r; cases r1 <;> rfl

/-! ### Without `OwnOnce` -/

/-- **An actor with two entries of one key**: the state holds the counts 5
and 7 of actor 0 under key 0 (dots `(0, 1)` and `(0, 2)`; `dots_valid`
accepts it). `ormap_counter_event` replaces the first by `5 + 1` and
leaves the second, so the actor still holds two entries; the model's
`counterInc` leaves the actor exactly one entry (`counterInc_single`), so
it holds no entry `(0, (0, 7))`. `OwnOnce` is a precondition of
`ormap_counter_event_refines` that the code does not check. -/
theorem ormap_counter_event_two_own :
    ormap_counter_event #[⟨5, 1⟩, ⟨7, 2⟩] 2 #[2] 0 0 1 #[default] true 20 =
      some (.Ok ⟨2, ⟨6, 3⟩, true, 1⟩, #[⟨6, 3⟩, ⟨7, 2⟩], #[3], #[⟨5, 1⟩]) ∧
    ∀ S : DotStore (UInt32 × (Nat × Nat)),
      ¬ (OrMap.counterInc S 0 0 6 (0, 3)).entries ((0, (0, 7)), (0, 2)) := by
  refine ⟨by decide +kernel, fun S h => ?_⟩
  have h' := (OrMap.counterInc_single S 0 0 6 7 (0, 3) (0, 2)).mp h
  omega

end WrapperRefinement

end Oak.Stdlib.Crdt
