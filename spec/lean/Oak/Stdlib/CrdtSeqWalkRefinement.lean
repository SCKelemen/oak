import Oak.Stdlib.CrdtSeqLinkRefinement

/-!
# Oak.Stdlib.CrdtSeqWalkRefinement — the threaded walk of `seq_index`

The third loop of the extracted `seq_index` (`CrdtExtracted.lean`; source
`stdlib/crdt_seq.oak`): the traversal of the tree in document order with
no recursion and no stack. The loop is a machine with four states over
the scratch that `CrdtSeqLinkRefinement.lean` describes; this module says
what it writes, for any child lists that the scratch threads.

* `walkN kd f x r l` is `walkC` on array positions: `kd x s` lists the
  positions of the children of position `x` on side `s`. `FitsN kd f x`:
  the subtree of `x` has fewer than `f` levels below it, so `walkN` at
  depth `f` is the whole subtree.
* One lemma per transition of the machine (`walk_step0_leaf` to
  `walk_step3`), each an equation between the loop at `fuel + 1` and the
  loop at `fuel` in the next state.
* `NodeSpec f` is the statement for one subtree: entered in state 0 at
  `x`, the loop reaches state 2 at `x` with the same columns, having
  written the entries of `walkN kd f x` to the three output columns, in
  `3 * entries - 1` iterations. It changes only the first-child words of
  the positions of the subtree and the output words it writes (`Frame`).
  `walk_list` is the statement for a list of siblings, which returns to
  the parent by the last sibling's link; **`walk_node`** proves `NodeSpec`
  at every depth, by induction on the depth with `walk_list` for the
  children; **`walk_root`** is the whole loop from the first child of the
  root.

The proof needs the entries of a walk to be distinct positions: the
first-child word of a node is overwritten when the walk passes it, so the
subtree of a later sibling must not hold a node the walk has passed. On a
valid state that is `orderC_pairwise` (`CrdtSeqShapeRefinement.lean`).
-/

set_option autoImplicit false
set_option maxRecDepth 8000

namespace Oak.Stdlib.Crdt.SeqRefinement

open Oak.Stdlib.Crdt.MergeRefinement
open Oak.Stdlib.Crdt.MutatorRefinement

/-! ## One step of the walk -/

theorem st03 : ((0 : UInt32) != 3) = true := by decide
theorem st00 : ((0 : UInt32) == 0) = true := by decide
theorem st13 : ((1 : UInt32) != 3) = true := by decide
theorem st10 : ((1 : UInt32) == 0) = false := by decide
theorem st11 : ((1 : UInt32) == 1) = true := by decide
theorem st23 : ((2 : UInt32) != 3) = true := by decide
theorem st20 : ((2 : UInt32) == 0) = false := by decide
theorem st21 : ((2 : UInt32) == 1) = false := by decide
theorem st33 : ((3 : UInt32) != 3) = false := by decide

theorem bne_false_of_eq {a b : UInt32} (h : a = b) : (a != b) = false := by rw [h]; simp
theorem bne_true_of_ne {a b : UInt32} (h : a ≠ b) : (a != b) = true := by simpa using h
theorem beq_true_of_eq {a b : UInt32} (h : a = b) : (a == b) = true := by rw [h]; simp
theorem beq_false_of_ne {a b : UInt32} (h : a ≠ b) : (a == b) = false := by simpa using h

section Steps

-- One simp set serves every step; each step uses part of it.
set_option linter.unusedSimpArgs false

variable (nodes : Array SeqNode) (S : Array UInt32) (N fr nx out outr outl k x r l : UInt32)
  (fuel : Nat)

theorem walk_step0_leaf (h : S.getD x.toNat 0 = SEQ_NONE) :
    seq_index.loop3 nodes S N fr nx out outr outl k x r l 0 (fuel + 1) =
      seq_index.loop3 nodes S N fr nx out outr outl k x r l 1 fuel := by
  conv => lhs; unfold seq_index.loop3
  simp only [st03, st00, st13, st10, st11, st23, st20, st21, st33, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def, seq_max32, seq_is_deleted_eq, seq_is_right_eq, Bool.false_eq_true, ↓reduceIte,
    bne_false_of_eq h]

theorem walk_step0_down (h : S.getD x.toNat 0 ≠ SEQ_NONE) :
    seq_index.loop3 nodes S N fr nx out outr outl k x r l 0 (fuel + 1) =
      seq_index.loop3 nodes (S.setIfInBounds x.toNat l) N fr nx out outr outl k (S.getD x.toNat 0) r
        ((if decide (r < l) = true then l else r) + 1) 0 fuel := by
  conv => lhs; unfold seq_index.loop3
  simp only [st03, st00, st13, st10, st11, st23, st20, st21, st33, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def, seq_max32, seq_is_deleted_eq, seq_is_right_eq, Bool.false_eq_true, ↓reduceIte,
    bne_true_of_ne h]

/-- The scratch after the walk emits `x` at output position `k`. -/
def emitted (nodes : Array SeqNode) (S : Array UInt32) (out outr outl k x r l : UInt32) :
    Array UInt32 :=
  ((S.setIfInBounds (out + k).toNat
      (if isDeleted (nodes.getD x.toNat default) = true then x ||| SEQ_GONE else x)).setIfInBounds
    (outr + k).toNat r).setIfInBounds (outl + k).toNat l

theorem walk_step1_leaf
    (h : (emitted nodes S out outr outl k x r l).getD (fr + x).toNat 0 = SEQ_NONE) :
    seq_index.loop3 nodes S N fr nx out outr outl k x r l 1 (fuel + 1) =
      seq_index.loop3 nodes (emitted nodes S out outr outl k x r l) N fr nx out outr outl (k + 1) x
        r l 2 fuel := by
  conv => lhs; unfold seq_index.loop3
  unfold emitted at h ⊢
  simp only [st03, st00, st13, st10, st11, st23, st20, st21, st33, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def, seq_max32, seq_is_deleted_eq, seq_is_right_eq, Bool.false_eq_true, ↓reduceIte,
    bne_false_of_eq h]

theorem walk_step1_down
    (h : (emitted nodes S out outr outl k x r l).getD (fr + x).toNat 0 ≠ SEQ_NONE) :
    seq_index.loop3 nodes S N fr nx out outr outl k x r l 1 (fuel + 1) =
      seq_index.loop3 nodes ((emitted nodes S out outr outl k x r l).setIfInBounds (fr + x).toNat r)
        N fr nx out outr outl (k + 1) ((emitted nodes S out outr outl k x r l).getD (fr + x).toNat 0)
        ((if decide (r < l) = true then l else r) + 1) l 0 fuel := by
  conv => lhs; unfold seq_index.loop3
  unfold emitted at h ⊢
  simp only [st03, st00, st13, st10, st11, st23, st20, st21, st33, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def, seq_max32, seq_is_deleted_eq, seq_is_right_eq, Bool.false_eq_true, ↓reduceIte,
    bne_true_of_ne h]

theorem walk_step2_next (h : S.getD (nx + x).toNat 0 &&& SEQ_GONE = 0) :
    seq_index.loop3 nodes S N fr nx out outr outl k x r l 2 (fuel + 1) =
      seq_index.loop3 nodes S N fr nx out outr outl k (S.getD (nx + x).toNat 0) r l 0 fuel := by
  conv => lhs; unfold seq_index.loop3
  simp only [st03, st00, st13, st10, st11, st23, st20, st21, st33, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def, seq_max32, seq_is_deleted_eq, seq_is_right_eq, Bool.false_eq_true, ↓reduceIte,
    beq_true_of_eq h]

theorem walk_step2_left (h : S.getD (nx + x).toNat 0 &&& SEQ_GONE ≠ 0)
    (hr : isRight (nodes.getD x.toNat default) = false) :
    seq_index.loop3 nodes S N fr nx out outr outl k x r l 2 (fuel + 1) =
      seq_index.loop3 nodes S N fr nx out outr outl k (S.getD (nx + x).toNat 0 &&& SEQ_SLOT) r
        (S.getD (S.getD (nx + x).toNat 0 &&& SEQ_SLOT).toNat 0) 1 fuel := by
  conv => lhs; unfold seq_index.loop3
  simp only [st03, st00, st13, st10, st11, st23, st20, st21, st33, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def, seq_max32, seq_is_deleted_eq, seq_is_right_eq, Bool.false_eq_true, ↓reduceIte,
    beq_false_of_ne h, hr]

theorem walk_step2_right (h : S.getD (nx + x).toNat 0 &&& SEQ_GONE ≠ 0)
    (hr : isRight (nodes.getD x.toNat default) = true)
    (hq : S.getD (nx + x).toNat 0 &&& SEQ_SLOT ≠ N) :
    seq_index.loop3 nodes S N fr nx out outr outl k x r l 2 (fuel + 1) =
      seq_index.loop3 nodes S N fr nx out outr outl k (S.getD (nx + x).toNat 0 &&& SEQ_SLOT)
        (S.getD (fr + (S.getD (nx + x).toNat 0 &&& SEQ_SLOT)).toNat 0) l 2 fuel := by
  conv => lhs; unfold seq_index.loop3
  simp only [st03, st00, st13, st10, st11, st23, st20, st21, st33, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def, seq_max32, seq_is_deleted_eq, seq_is_right_eq, Bool.false_eq_true, ↓reduceIte,
    beq_false_of_ne h, hr, beq_false_of_ne hq]

theorem walk_step2_root (h : S.getD (nx + x).toNat 0 &&& SEQ_GONE ≠ 0)
    (hr : isRight (nodes.getD x.toNat default) = true)
    (hq : S.getD (nx + x).toNat 0 &&& SEQ_SLOT = N) :
    seq_index.loop3 nodes S N fr nx out outr outl k x r l 2 (fuel + 1) =
      seq_index.loop3 nodes S N fr nx out outr outl k x r l 3 fuel := by
  conv => lhs; unfold seq_index.loop3
  simp only [st03, st00, st13, st10, st11, st23, st20, st21, st33, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def, seq_max32, seq_is_deleted_eq, seq_is_right_eq, Bool.false_eq_true, ↓reduceIte,
    beq_false_of_ne h, hr, beq_true_of_eq hq]

theorem walk_step3 :
    seq_index.loop3 nodes S N fr nx out outr outl k x r l 3 (fuel + 1) =
      some (S, k, x, r, l, 3) := by
  conv => lhs; unfold seq_index.loop3
  simp only [st03, st00, st13, st10, st11, st23, st20, st21, st33, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def, seq_max32, seq_is_deleted_eq, seq_is_right_eq, Bool.false_eq_true, ↓reduceIte]

end Steps

/-! ## The walk by array position -/

/-- An entry of the walk by position: the array position and the two depth
columns. -/
abbrev IEntry : Type := Nat × Nat × Nat

/-- `walkC` on array positions: `kd x s` lists the positions of the
children of position `x` on side `s`. -/
def walkN (kd : Nat → Bool → List Nat) : Nat → Nat → Nat → Nat → List IEntry
  | 0, _, _, _ => []
  | f + 1, x, r, l =>
    (kd x false).flatMap (fun c => walkN kd f c r (max r l + 1)) ++
      (x, r, l) :: (kd x true).flatMap (fun c => walkN kd f c (max r l + 1) l)

/-- The walks of a list of siblings. -/
def flatN (kd : Nat → Bool → List Nat) (f : Nat) (js : List Nat) (r l : Nat) : List IEntry :=
  js.flatMap (fun c => walkN kd f c r l)

theorem flatN_cons (kd : Nat → Bool → List Nat) (f : Nat) (j : Nat) (js : List Nat) (r l : Nat) :
    flatN kd f (j :: js) r l = walkN kd f j r l ++ flatN kd f js r l := rfl

theorem walkN_succ (kd : Nat → Bool → List Nat) (f x r l : Nat) :
    walkN kd (f + 1) x r l =
      flatN kd f (kd x false) r (max r l + 1) ++
        (x, r, l) :: flatN kd f (kd x true) (max r l + 1) l := rfl

/-- The subtree of position `x` has fewer than `f` levels below it. -/
def FitsN (kd : Nat → Bool → List Nat) : Nat → Nat → Prop
  | 0, _ => False
  | f + 1, x => ∀ s j, j ∈ kd x s → FitsN kd f j

theorem walkN_lt (kd : Nat → Bool → List Nat) (n : Nat) (hkd : ∀ p s j, j ∈ kd p s → j < n) :
    ∀ (f x r l : Nat) (e : IEntry), x < n → e ∈ walkN kd f x r l → e.1 < n := by
  intro f
  induction f with
  | zero => intro x r l e _ h; exact absurd h List.not_mem_nil
  | succ f ih =>
    intro x r l e hx h
    rw [walkN_succ, List.mem_append, List.mem_cons] at h
    unfold flatN at h
    rw [List.mem_flatMap, List.mem_flatMap] at h
    rcases h with ⟨c, hc, he⟩ | rfl | ⟨c, hc, he⟩
    · exact ih c _ _ e (hkd _ _ c hc) he
    · exact hx
    · exact ih c _ _ e (hkd _ _ c hc) he

theorem flatN_lt (kd : Nat → Bool → List Nat) (n : Nat) (hkd : ∀ p s j, j ∈ kd p s → j < n)
    (f : Nat) (js : List Nat) (r l : Nat) (hjs : ∀ c, c ∈ js → c < n) (e : IEntry)
    (he : e ∈ flatN kd f js r l) : e.1 < n := by
  unfold flatN at he
  rw [List.mem_flatMap] at he
  obtain ⟨c, hc, he⟩ := he
  exact walkN_lt kd n hkd f c r l e (hjs c hc) he

/-- The order word the walk emits for position `j`. -/
def outWord (nodes : Array SeqNode) (j : Nat) : UInt32 :=
  if isDeleted (nodes.getD j default) = true then UInt32.ofNat j ||| SEQ_GONE else UInt32.ofNat j

/-- What the walk needs of its surroundings: the layout of the scratch, the
child lists `kd` and the next-sibling words `g` that thread them. -/
structure WalkEnv (nodes : Array SeqNode) (kd : Nat → Bool → List Nat) (g : Nat → UInt32)
    (N fr nx out outr outl : UInt32) : Prop where
  small : 6 * nodes.size + 2 < 2 ^ 32
  hN : N.toNat = nodes.size
  hfr : fr.toNat = nodes.size + 1
  hnx : nx.toNat = 2 * nodes.size + 2
  hout : out.toNat = 3 * nodes.size + 2
  houtr : outr.toNat = 4 * nodes.size + 2
  houtl : outl.toNat = 5 * nodes.size + 2
  kid : ∀ p s j, j ∈ kd p s → j < nodes.size ∧ isRight (nodes.getD j default) = s
  link : ∀ p s, p ≤ nodes.size → Chained g p (kd p s)

/-- What a stretch of the walk that emits the entries `W` from output
position `k` leaves alone: the next-sibling words, the first-child words of
every position outside `W`, and the outputs below `k`. -/
structure Frame (n k : Nat) (W : List IEntry) (S S' : Array UInt32) : Prop where
  size : S'.size = S.size
  nx : ∀ j, j < n → S'.getD (2 * n + 2 + j) 0 = S.getD (2 * n + 2 + j) 0
  heads : ∀ y, y < n → (∀ e, e ∈ W → e.1 ≠ y) →
    S'.getD y 0 = S.getD y 0 ∧ S'.getD (n + 1 + y) 0 = S.getD (n + 1 + y) 0
  kept : ∀ i, i < k → S'.getD (3 * n + 2 + i) 0 = S.getD (3 * n + 2 + i) 0 ∧
    S'.getD (4 * n + 2 + i) 0 = S.getD (4 * n + 2 + i) 0 ∧
    S'.getD (5 * n + 2 + i) 0 = S.getD (5 * n + 2 + i) 0

theorem Frame.refl (n k : Nat) (W : List IEntry) (S : Array UInt32) : Frame n k W S S :=
  ⟨rfl, fun _ _ => rfl, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl, rfl⟩⟩

theorem Frame.trans {n k k1 k2 : Nat} {W W1 W2 : List IEntry} {S S1 S2 : Array UInt32}
    (h1 : Frame n k1 W1 S S1) (h2 : Frame n k2 W2 S1 S2) (hk1 : k ≤ k1) (hk2 : k ≤ k2)
    (hW1 : ∀ e, e ∈ W1 → e ∈ W) (hW2 : ∀ e, e ∈ W2 → e ∈ W) : Frame n k W S S2 := by
  refine ⟨by rw [h2.size, h1.size], fun j hj => by rw [h2.nx j hj, h1.nx j hj], ?_, ?_⟩
  · intro y hy hW
    have a := h1.heads y hy (fun e he => hW e (hW1 e he))
    have b := h2.heads y hy (fun e he => hW e (hW2 e he))
    exact ⟨by rw [b.1, a.1], by rw [b.2, a.2]⟩
  · intro i hi
    have a := h1.kept i (by omega)
    have b := h2.kept i (by omega)
    exact ⟨by rw [b.1, a.1], by rw [b.2.1, a.2.1], by rw [b.2.2, a.2.2]⟩

/-- One write outside what the frame protects. -/
theorem frame_set (n k : Nat) (W : List IEntry) (S : Array UInt32) (a : Nat) (v : UInt32)
    (hnx : a < 2 * n + 2 ∨ 3 * n + 2 ≤ a)
    (hheads : ∀ y, y < n → (∀ e, e ∈ W → e.1 ≠ y) → a ≠ y ∧ a ≠ n + 1 + y)
    (hkept : ∀ i, i < k → a ≠ 3 * n + 2 + i ∧ a ≠ 4 * n + 2 + i ∧ a ≠ 5 * n + 2 + i) :
    Frame n k W S (S.setIfInBounds a v) := by
  refine ⟨Array.size_setIfInBounds, fun j hj => ?_, fun y hy hW => ?_, fun i hi => ?_⟩
  · rw [getD_set, if_neg (by omega)]
  · have := hheads y hy hW
    exact ⟨by rw [getD_set, if_neg (fun h => this.1 h.1)],
      by rw [getD_set, if_neg (fun h => this.2 h.1)]⟩
  · have := hkept i hi
    exact ⟨by rw [getD_set, if_neg (fun h => this.1 h.1)],
      by rw [getD_set, if_neg (fun h => this.2.1 h.1)],
      by rw [getD_set, if_neg (fun h => this.2.2 h.1)]⟩

/-- The three output columns hold the entries `W` from position `k`. -/
def Wrote (nodes : Array SeqNode) (k : Nat) (W : List IEntry) (S : Array UInt32) : Prop :=
  ∀ i e, W[i]? = some e →
    S.getD (3 * nodes.size + 2 + (k + i)) 0 = outWord nodes e.1 ∧
    (S.getD (4 * nodes.size + 2 + (k + i)) 0).toNat = e.2.1 ∧
    (S.getD (5 * nodes.size + 2 + (k + i)) 0).toNat = e.2.2

theorem Wrote.nil (nodes : Array SeqNode) (k : Nat) (S : Array UInt32) : Wrote nodes k [] S := by
  intro i e h
  exact absurd h (by simp)

theorem Wrote.frame {nodes : Array SeqNode} {k k' : Nat} {W W' : List IEntry} {S S' : Array UInt32}
    (hw : Wrote nodes k W S) (hf : Frame nodes.size k' W' S S') (hk : k + W.length ≤ k') :
    Wrote nodes k W S' := by
  intro i e h
  have hi : i < W.length := by
    apply Classical.byContradiction
    intro hge
    rw [List.getElem?_eq_none (by omega)] at h
    exact absurd h (by simp)
  have a := hf.kept (k + i) (by omega)
  have b := hw i e h
  exact ⟨by rw [a.1]; exact b.1, by rw [a.2.1]; exact b.2.1, by rw [a.2.2]; exact b.2.2⟩

theorem Wrote.append {nodes : Array SeqNode} {k : Nat} {W1 W2 : List IEntry} {S : Array UInt32}
    (h1 : Wrote nodes k W1 S) (h2 : Wrote nodes (k + W1.length) W2 S) :
    Wrote nodes k (W1 ++ W2) S := by
  intro i e h
  by_cases hi : i < W1.length
  · rw [List.getElem?_append_left hi] at h
    exact h1 i e h
  · rw [List.getElem?_append_right (by omega)] at h
    have := h2 (i - W1.length) e h
    rw [show k + W1.length + (i - W1.length) = k + i by omega] at this
    exact this

/-! ## Words of the links -/

theorem gone_and (w : UInt32) : (w ||| SEQ_GONE) &&& SEQ_GONE ≠ 0 := by
  have := slotGone_gone w
  unfold slotGone at this
  exact bne_iff_ne.mp this

theorem gone_slot (p : Nat) (hp : p < 2147483648) :
    (UInt32.ofNat p ||| SEQ_GONE) &&& SEQ_SLOT = UInt32.ofNat p := by
  apply UInt32.toNat.inj
  have h1 := slotAt_gone (UInt32.ofNat p)
  have h2 := (slot_small (UInt32.ofNat p) (by rw [ofNat_toNat_lt p (by omega)]; exact hp)).1
  unfold slotAt at h1 h2
  rw [h1, h2]

theorem small_and (j : Nat) (hj : j < 2147483648) : UInt32.ofNat j &&& SEQ_GONE = 0 := by
  have h2 := (slot_small (UInt32.ofNat j) (by rw [ofNat_toNat_lt j (by omega)]; exact hj)).2
  unfold slotGone at h2
  simpa using h2

theorem maxw_toNat (a b : UInt32) :
    (if decide (a < b) = true then b else a).toNat = max a.toNat b.toNat := by
  by_cases h : a < b
  · rw [if_pos (decide_eq_true h)]
    have := UInt32.lt_iff_toNat_lt.mp h
    omega
  · rw [if_neg (by rw [decide_eq_false h]; decide)]
    have : ¬ a.toNat < b.toNat := fun h' => h (UInt32.lt_iff_toNat_lt.mpr h')
    omega

/-! ## The walk of a subtree -/

/-- Two entries name different positions. -/
abbrev NeI (a b : IEntry) : Prop := a.1 ≠ b.1

/-- **What the walk does on the subtree of one position**, entered in
state 0 at `x` with columns `(r, l)` and `k` entries emitted: it reaches
state 2 at `x` with the same columns, having emitted the entries of
`walkN` in order, in three loop iterations per entry less one. The
first-child words of the subtree must be untouched at entry. -/
def NodeSpec (nodes : Array SeqNode) (kd : Nat → Bool → List Nat) (g : Nat → UInt32)
    (N fr nx out outr outl : UInt32) (f : Nat) : Prop :=
  ∀ (S : Array UInt32) (k x r l : UInt32),
    FitsN kd f x.toNat → x.toNat < nodes.size → max r.toNat l.toNat + f < 2 ^ 32 →
    (walkN kd f x.toNat r.toNat l.toNat).Pairwise NeI →
    k.toNat + (walkN kd f x.toNat r.toNat l.toNat).length ≤ nodes.size →
    6 * nodes.size + 2 ≤ S.size →
    (∀ j, j < nodes.size → S.getD (2 * nodes.size + 2 + j) 0 = g j) →
    (∀ e, e ∈ walkN kd f x.toNat r.toNat l.toNat →
      S.getD e.1 0 = firstW (kd e.1 false) ∧
      S.getD (nodes.size + 1 + e.1) 0 = firstW (kd e.1 true)) →
    ∃ (S' : Array UInt32) (k' : UInt32),
      (∀ fuel, seq_index.loop3 nodes S N fr nx out outr outl k x r l 0
          (fuel + 3 * (walkN kd f x.toNat r.toNat l.toNat).length) =
        seq_index.loop3 nodes S' N fr nx out outr outl k' x r l 2 (fuel + 1)) ∧
      k'.toNat = k.toNat + (walkN kd f x.toNat r.toNat l.toNat).length ∧
      Frame nodes.size k.toNat (walkN kd f x.toNat r.toNat l.toNat) S S' ∧
      Wrote nodes k.toNat (walkN kd f x.toNat r.toNat l.toNat) S'

/-- **The walk over a list of siblings** under position `p` (the root for
`p = len(nodes)`), entered in state 0 at the first of them: it emits their
subtrees in order and returns to the parent. From left children it
arrives in state 1 with the left column read back from the parent's
first-left word; from right children in state 2 with the right column
read back from the parent's first-right word, or in state 3 when the
parent is the root. -/
theorem walk_list {nodes : Array SeqNode} {kd : Nat → Bool → List Nat} {g : Nat → UInt32}
    {N fr nx out outr outl : UInt32} (env : WalkEnv nodes kd g N fr nx out outr outl) (f : Nat)
    (hnode : NodeSpec nodes kd g N fr nx out outr outl f) (p : Nat) (hp : p ≤ nodes.size)
    (s : Bool) (rk lk : UInt32) (hdepth : max rk.toNat lk.toNat + f < 2 ^ 32) :
    ∀ (rest : List Nat) (j : Nat) (S : Array UInt32) (k x : UInt32),
      x.toNat = j → Chained g p (j :: rest) →
      (∀ c, c ∈ j :: rest → c < nodes.size ∧ isRight (nodes.getD c default) = s ∧ FitsN kd f c) →
      (flatN kd f (j :: rest) rk.toNat lk.toNat).Pairwise NeI →
      (∀ e, e ∈ flatN kd f (j :: rest) rk.toNat lk.toNat → e.1 ≠ p) →
      k.toNat + (flatN kd f (j :: rest) rk.toNat lk.toNat).length ≤ nodes.size →
      6 * nodes.size + 2 ≤ S.size →
      (∀ j, j < nodes.size → S.getD (2 * nodes.size + 2 + j) 0 = g j) →
      (∀ e, e ∈ flatN kd f (j :: rest) rk.toNat lk.toNat →
        S.getD e.1 0 = firstW (kd e.1 false) ∧
        S.getD (nodes.size + 1 + e.1) 0 = firstW (kd e.1 true)) →
      ∃ (S' : Array UInt32) (k' x' r' l' st' : UInt32),
        (∀ fuel, seq_index.loop3 nodes S N fr nx out outr outl k x rk lk 0
            (fuel + 3 * (flatN kd f (j :: rest) rk.toNat lk.toNat).length) =
          seq_index.loop3 nodes S' N fr nx out outr outl k' x' r' l' st' fuel) ∧
        k'.toNat = k.toNat + (flatN kd f (j :: rest) rk.toNat lk.toNat).length ∧
        Frame nodes.size k.toNat (flatN kd f (j :: rest) rk.toNat lk.toNat) S S' ∧
        Wrote nodes k.toNat (flatN kd f (j :: rest) rk.toNat lk.toNat) S' ∧
        (s = false → p < nodes.size → x'.toNat = p ∧ r' = rk ∧ l' = S.getD p 0 ∧ st' = 1) ∧
        (s = true → p < nodes.size →
          x'.toNat = p ∧ r' = S.getD (nodes.size + 1 + p) 0 ∧ l' = lk ∧ st' = 2) ∧
        (s = true → p = nodes.size → st' = 3) := by
  have hsm := env.small
  intro rest
  induction rest with
  | nil =>
    intro j S k x hx hch hmem hpw hnp hlen hS hNX hpr
    have hF : flatN kd f [j] rk.toNat lk.toNat = walkN kd f j rk.toNat lk.toNat := by
      rw [flatN_cons]; exact List.append_nil _
    rw [hF] at hpw hnp hlen hpr ⊢
    have hj := hmem j List.mem_cons_self
    rw [← hx] at hpw hnp hlen hpr hj ⊢
    obtain ⟨S1, k1, e1, hk1, Fr1, Wr1⟩ := hnode S k x rk lk hj.2.2 hj.1 hdepth hpw hlen hS hNX hpr
    have hnxx : (nx + x).toNat = 2 * nodes.size + 2 + x.toNat := by
      rw [add_toNat nx x (by rw [env.hnx]; omega), env.hnx]
    have hnext : S1.getD (nx + x).toNat 0 = UInt32.ofNat p ||| SEQ_GONE := by
      rw [hnxx, Fr1.nx x.toNat hj.1, hNX x.toNat hj.1, hx]
      exact hch.1
    have hg := gone_and (UInt32.ofNat p)
    have hq := gone_slot p (by omega)
    have hqn : (UInt32.ofNat p).toNat = p := ofNat_toNat_lt p (by omega)
    cases s with
    | false =>
      refine ⟨S1, k1, UInt32.ofNat p, rk, S1.getD p 0, 1, fun fuel => ?_, hk1, Fr1, Wr1,
        fun _ hpn => ⟨hqn, rfl, (Fr1.heads p hpn hnp).1, rfl⟩, (fun h => by cases h),
        (fun h => by cases h)⟩
      rw [e1 fuel, walk_step2_left nodes S1 N fr nx out outr outl k1 x rk lk fuel
        (by rw [hnext]; exact hg) hj.2.1, hnext, hq, hqn]
    | true =>
      by_cases hpn : p = nodes.size
      · refine ⟨S1, k1, x, rk, lk, 3, fun fuel => ?_, hk1, Fr1, Wr1, (fun h => by cases h),
          (fun _ h => by omega), fun _ _ => rfl⟩
        rw [e1 fuel, walk_step2_root nodes S1 N fr nx out outr outl k1 x rk lk fuel
          (by rw [hnext]; exact hg) hj.2.1
          (by rw [hnext, hq]; exact UInt32.toNat.inj (by rw [hqn, env.hN, hpn]))]
      · have hplt : p < nodes.size := by omega
        have hfrq : (fr + UInt32.ofNat p).toNat = nodes.size + 1 + p := by
          rw [add_toNat fr _ (by rw [env.hfr, hqn]; omega), env.hfr, hqn]
        refine ⟨S1, k1, UInt32.ofNat p, S1.getD (nodes.size + 1 + p) 0, lk, 2, fun fuel => ?_, hk1,
          Fr1, Wr1, (fun h => by cases h),
          fun _ _ => ⟨hqn, (Fr1.heads p hplt hnp).2, rfl, rfl⟩, (fun _ h => by omega)⟩
        rw [e1 fuel, walk_step2_right nodes S1 N fr nx out outr outl k1 x rk lk fuel
          (by rw [hnext]; exact hg) hj.2.1
          (by
            rw [hnext, hq]
            intro h
            have := congrArg UInt32.toNat h
            rw [hqn, env.hN] at this
            exact hpn this), hnext, hq, hfrq]
  | cons j' rest ih =>
    intro j S k x hx hch hmem hpw hnp hlen hS hNX hpr
    rw [flatN_cons] at hpw hnp hlen hpr ⊢
    rw [List.pairwise_append] at hpw
    rw [List.length_append] at hlen
    have hj := hmem j List.mem_cons_self
    have hj' := hmem j' (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [← hx] at hpw hnp hlen hpr hj ⊢
    obtain ⟨S1, k1, e1, hk1, Fr1, Wr1⟩ := hnode S k x rk lk hj.2.2 hj.1 hdepth hpw.1 (by omega) hS
      hNX (fun e he => hpr e (List.mem_append_left _ he))
    have hnxx : (nx + x).toNat = 2 * nodes.size + 2 + x.toNat := by
      rw [add_toNat nx x (by rw [env.hnx]; omega), env.hnx]
    have hnext : S1.getD (nx + x).toNat 0 = UInt32.ofNat j' := by
      rw [hnxx, Fr1.nx x.toNat hj.1, hNX x.toNat hj.1, hx]
      exact hch.1
    have hjn : (UInt32.ofNat j').toNat = j' := ofNat_toNat_lt j' (by omega)
    have hlt : ∀ e, e ∈ flatN kd f (j' :: rest) rk.toNat lk.toNat → e.1 < nodes.size :=
      fun e he => flatN_lt kd nodes.size (fun p s c hc => (env.kid p s c hc).1) f _ _ _
        (fun c hc => (hmem c (List.mem_cons_of_mem _ hc)).1) e he
    obtain ⟨S2, k2, x', r', l', st', e2, hk2, Fr2, Wr2, exL, exR, exRoot⟩ :=
      ih j' S1 k1 (UInt32.ofNat j') hjn hch.2 (fun c hc => hmem c (List.mem_cons_of_mem _ hc))
        hpw.2.1 (fun e he => hnp e (List.mem_append_right _ he)) (by omega)
        (by rw [Fr1.size]; exact hS) (fun i hi => by rw [Fr1.nx i hi]; exact hNX i hi)
        (fun e he => by
          have hne : ∀ a, a ∈ walkN kd f x.toNat rk.toNat lk.toNat → a.1 ≠ e.1 :=
            fun a ha => hpw.2.2 a ha e he
          have := Fr1.heads e.1 (hlt e he) hne
          rw [this.1, this.2]
          exact hpr e (List.mem_append_right _ he))
    have hnp1 : ∀ e, e ∈ walkN kd f x.toNat rk.toNat lk.toNat → e.1 ≠ p :=
      fun e he => hnp e (List.mem_append_left _ he)
    refine ⟨S2, k2, x', r', l', st', fun fuel => ?_, by rw [hk2, hk1, List.length_append]; omega,
      Fr1.trans Fr2 (Nat.le_refl _) (by omega) (fun e he => List.mem_append_left _ he)
        (fun e he => List.mem_append_right _ he),
      (Wr1.frame Fr2 (by omega)).append (by rw [← hk1]; exact Wr2), ?_, ?_, exRoot⟩
    · rw [show fuel + 3 * (walkN kd f x.toNat rk.toNat lk.toNat ++
          flatN kd f (j' :: rest) rk.toNat lk.toNat).length =
        (fuel + 3 * (flatN kd f (j' :: rest) rk.toNat lk.toNat).length) +
          3 * (walkN kd f x.toNat rk.toNat lk.toNat).length by rw [List.length_append]; omega,
        e1, walk_step2_next nodes S1 N fr nx out outr outl k1 x rk lk _
          (by rw [hnext]; exact small_and j' (by omega)), hnext, e2]
    · intro hs hpn
      have := exL hs hpn
      rw [(Fr1.heads p hpn hnp1).1] at this
      exact this
    · intro hs hpn
      have := exR hs hpn
      rw [(Fr1.heads p hpn hnp1).2] at this
      exact this

/-- **The walk emits the subtree of every position that fits its depth.** -/
theorem walk_node {nodes : Array SeqNode} {kd : Nat → Bool → List Nat} {g : Nat → UInt32}
    {N fr nx out outr outl : UInt32} (env : WalkEnv nodes kd g N fr nx out outr outl) :
    ∀ f, NodeSpec nodes kd g N fr nx out outr outl f := by
  have hsm := env.small
  intro f
  induction f with
  | zero => intro S k x r l hfit; exact absurd hfit (fun h => h)
  | succ f ih =>
    intro S k x r l hfit hx hdepth hpw hlen hS hNX hpr
    rw [walkN_succ] at hpw hlen hpr ⊢
    have hl1 : ((if decide (r < l) = true then l else r) + 1).toNat = max r.toNat l.toNat + 1 := by
      rw [toNat_succ _ (by rw [maxw_toNat]; omega), maxw_toNat]
    obtain ⟨FL, hFL⟩ : ∃ FL, FL = flatN kd f (kd x.toNat false) r.toNat (max r.toNat l.toNat + 1) :=
      ⟨_, rfl⟩
    obtain ⟨FR, hFR⟩ : ∃ FR, FR = flatN kd f (kd x.toNat true) (max r.toNat l.toNat + 1) l.toNat :=
      ⟨_, rfl⟩
    rw [← hFL, ← hFR] at hpw hlen hpr ⊢
    rw [List.pairwise_append, List.pairwise_cons] at hpw
    obtain ⟨pFL, ⟨hxFR, pFR⟩, hcross⟩ := hpw
    rw [List.length_append, List.length_cons] at hlen
    have hxFL : ∀ e, e ∈ FL → e.1 ≠ x.toNat := fun e he => hcross e he _ List.mem_cons_self
    have hxFR' : ∀ e, e ∈ FR → e.1 ≠ x.toNat := fun e he h => hxFR e he h.symm
    have hLR : ∀ a, a ∈ FL → ∀ b, b ∈ FR → a.1 ≠ b.1 :=
      fun a ha b hb => hcross a ha b (List.mem_cons_of_mem _ hb)
    have hkid : ∀ s c, c ∈ kd x.toNat s →
        c < nodes.size ∧ isRight (nodes.getD c default) = s ∧ FitsN kd f c :=
      fun s c hc => ⟨(env.kid _ _ c hc).1, (env.kid _ _ c hc).2, hfit s c hc⟩
    have hkdlt : ∀ p s c, c ∈ kd p s → c < nodes.size := fun p s c hc => (env.kid p s c hc).1
    have hltL : ∀ e, e ∈ FL → e.1 < nodes.size := by
      rw [hFL]
      exact fun e he => flatN_lt kd nodes.size hkdlt f _ _ _ (fun c hc => (hkid false c hc).1) e he
    have hltR : ∀ e, e ∈ FR → e.1 < nodes.size := by
      rw [hFR]
      exact fun e he => flatN_lt kd nodes.size hkdlt f _ _ _ (fun c hc => (hkid true c hc).1) e he
    have hpr0 := hpr (x.toNat, r.toNat, l.toNat) (List.mem_append_right _ List.mem_cons_self)
    -- Down the left children and back to `x` in state 1.
    have ph1 : ∃ (SA : Array UInt32) (kA : UInt32),
        (∀ fuel, seq_index.loop3 nodes S N fr nx out outr outl k x r l 0
            (fuel + 3 * FL.length + 1) =
          seq_index.loop3 nodes SA N fr nx out outr outl kA x r l 1 fuel) ∧
        kA.toNat = k.toNat + FL.length ∧
        Frame nodes.size k.toNat ((x.toNat, r.toNat, l.toNat) :: FL) S SA ∧
        SA.getD (nodes.size + 1 + x.toNat) 0 = S.getD (nodes.size + 1 + x.toNat) 0 ∧
        Wrote nodes k.toNat FL SA := by
      cases hkL : kd x.toNat false with
      | nil =>
        have hFL0 : FL = [] := by rw [hFL, hkL]; rfl
        refine ⟨S, k, fun fuel => ?_, by rw [hFL0]; rfl, Frame.refl _ _ _ _, rfl,
          by rw [hFL0]; exact Wrote.nil _ _ _⟩
        rw [hFL0]
        exact walk_step0_leaf nodes S N fr nx out outr outl k x r l fuel
          (by rw [hpr0.1, hkL]; rfl)
      | cons j1 rest =>
        have hfirst : S.getD x.toNat 0 = UInt32.ofNat j1 := by rw [hpr0.1, hkL]; rfl
        have hj1 := hkid false j1 (by rw [hkL]; exact List.mem_cons_self)
        have hFL' : flatN kd f (j1 :: rest) r.toNat
            ((if decide (r < l) = true then l else r) + 1).toNat = FL := by rw [hl1, hFL, hkL]
        obtain ⟨S', k', x', r', l', st', eq, hk', Fr, Wr, exL, _, _⟩ :=
          walk_list env f ih x.toNat (Nat.le_of_lt hx) false r
            ((if decide (r < l) = true then l else r) + 1) (by rw [hl1]; omega)
            rest j1 (S.setIfInBounds x.toNat l) k (S.getD x.toNat 0)
            (by rw [hfirst]; exact ofNat_toNat_lt j1 (by omega))
            (by have := env.link x.toNat false (Nat.le_of_lt hx); rw [hkL] at this; exact this)
            (fun c hc => hkid false c (by rw [hkL]; exact hc))
            (by rw [hFL']; exact pFL) (by rw [hFL']; exact hxFL) (by rw [hFL']; omega)
            (by rw [Array.size_setIfInBounds]; exact hS)
            (fun i hi => by rw [getD_set, if_neg (by omega)]; exact hNX i hi)
            (by
              rw [hFL']
              intro e he
              have h1 := hxFL e he
              have h2 := hltL e he
              rw [getD_set, if_neg (fun h => h1 h.1.symm), getD_set, if_neg (by omega)]
              exact hpr e (List.mem_append_left _ he))
        rw [hFL'] at eq hk' Fr Wr
        obtain ⟨hx', hr', hl', hst'⟩ := exL rfl hx
        have hxe : x' = x := UInt32.toNat.inj hx'
        rw [getD_set, if_pos ⟨rfl, by omega⟩] at hl'
        subst hxe hr' hl' hst'
        refine ⟨S', k', fun fuel => ?_, hk', ?_, ?_, Wr⟩
        · rw [walk_step0_down nodes S N fr nx out outr outl k x' r' l' _
            (by rw [hfirst]; exact ofNat_ne_none j1 (by omega)), eq]
        · exact (frame_set nodes.size k.toNat [(x'.toNat, r'.toNat, l'.toNat)] S x'.toNat l'
              (Or.inl (by omega)) (fun y hy hW => ⟨fun h => hW _ List.mem_cons_self h, by omega⟩)
              (fun i hi => by omega)).trans Fr (Nat.le_refl _) (Nat.le_refl _)
            (fun e he => by rw [List.mem_singleton] at he; rw [he]; exact List.mem_cons_self)
            (fun e he => List.mem_cons_of_mem _ he)
        · rw [(Fr.heads x'.toNat hx hxFL).2, getD_set, if_neg (by omega)]
    obtain ⟨SA, kA, eqA, hkA, FrA, hSAx, WrA⟩ := ph1
    have hSAsz : 6 * nodes.size + 2 ≤ SA.size := by rw [FrA.size]; exact hS
    have ho : (out + kA).toNat = 3 * nodes.size + 2 + kA.toNat := by
      rw [add_toNat _ _ (by rw [env.hout]; omega), env.hout]
    have hor : (outr + kA).toNat = 4 * nodes.size + 2 + kA.toNat := by
      rw [add_toNat _ _ (by rw [env.houtr]; omega), env.houtr]
    have hol : (outl + kA).toNat = 5 * nodes.size + 2 + kA.toNat := by
      rw [add_toNat _ _ (by rw [env.houtl]; omega), env.houtl]
    have hfx : (fr + x).toNat = nodes.size + 1 + x.toNat := by
      rw [add_toNat _ _ (by rw [env.hfr]; omega), env.hfr]
    obtain ⟨SB, hSB⟩ : ∃ SB, SB = emitted nodes SA out outr outl kA x r l := ⟨_, rfl⟩
    have hSBsz : SB.size = SA.size := by
      rw [hSB]; unfold emitted; simp only [Array.size_setIfInBounds]
    have hSBget : ∀ a, a ≠ 3 * nodes.size + 2 + kA.toNat → a ≠ 4 * nodes.size + 2 + kA.toNat →
        a ≠ 5 * nodes.size + 2 + kA.toNat → SB.getD a 0 = SA.getD a 0 := by
      intro a h1 h2 h3
      rw [hSB]; unfold emitted
      rw [ho, hor, hol, getD_set, if_neg (fun h => h3 h.1.symm), getD_set,
        if_neg (fun h => h2 h.1.symm), getD_set, if_neg (fun h => h1 h.1.symm)]
    have FrB : Frame nodes.size kA.toNat [] SA SB :=
      ⟨hSBsz, fun j hj => hSBget _ (by omega) (by omega) (by omega),
        fun y hy _ => ⟨hSBget _ (by omega) (by omega) (by omega),
          hSBget _ (by omega) (by omega) (by omega)⟩,
        fun i hi => ⟨hSBget _ (by omega) (by omega) (by omega),
          hSBget _ (by omega) (by omega) (by omega), hSBget _ (by omega) (by omega) (by omega)⟩⟩
    have WrB : Wrote nodes kA.toNat [(x.toNat, r.toNat, l.toNat)] SB := by
      intro i e h
      have hi : i = 0 := by
        cases i with
        | zero => rfl
        | succ i => simp at h
      subst hi
      have he : e = (x.toNat, r.toNat, l.toNat) := by simpa using h.symm
      subst he
      rw [hSB]; unfold emitted
      rw [ho, hor, hol]
      refine ⟨?_, ?_, ?_⟩
      · rw [getD_set, if_neg (by omega), getD_set, if_neg (by omega), getD_set,
          if_pos ⟨by omega, by omega⟩]
        unfold outWord
        rw [UInt32.ofNat_toNat]
      · rw [getD_set, if_neg (by omega), getD_set,
          if_pos ⟨by omega, by rw [Array.size_setIfInBounds]; omega⟩]
      · rw [getD_set, if_pos ⟨by omega, by simp only [Array.size_setIfInBounds]; omega⟩]
    have hchild : SB.getD (fr + x).toNat 0 = firstW (kd x.toNat true) := by
      rw [hfx, hSBget _ (by omega) (by omega) (by omega), hSAx]; exact hpr0.2
    have hNXB : ∀ j, j < nodes.size → SB.getD (2 * nodes.size + 2 + j) 0 = g j :=
      fun j hj => by rw [FrB.nx j hj, FrA.nx j hj]; exact hNX j hj
    have hk1 : (kA + 1).toNat = kA.toNat + 1 := toNat_succ kA (by omega)
    -- Emit `x`, then down the right children and back to `x` in state 2.
    have ph2 : ∃ (S' : Array UInt32) (k' : UInt32),
        (∀ fuel, seq_index.loop3 nodes SA N fr nx out outr outl kA x r l 1
            (fuel + 3 * FR.length + 2) =
          seq_index.loop3 nodes S' N fr nx out outr outl k' x r l 2 (fuel + 1)) ∧
        k'.toNat = kA.toNat + 1 + FR.length ∧
        Frame nodes.size kA.toNat ((x.toNat, r.toNat, l.toNat) :: FR) SA S' ∧
        Wrote nodes kA.toNat ((x.toNat, r.toNat, l.toNat) :: FR) S' := by
      cases hkR : kd x.toNat true with
      | nil =>
        have hFR0 : FR = [] := by rw [hFR, hkR]; rfl
        refine ⟨SB, kA + 1, fun fuel => ?_, by rw [hk1, hFR0]; rfl, ?_, ?_⟩
        · rw [hFR0]
          have := walk_step1_leaf nodes SA N fr nx out outr outl kA x r l (fuel + 1)
            (by rw [← hSB, hchild, hkR]; rfl)
          rw [← hSB] at this
          exact this
        · rw [hFR0]
          exact FrB.trans (Frame.refl _ _ _ _) (Nat.le_refl _) (Nat.le_refl _)
            (fun e he => absurd he List.not_mem_nil) (fun e he => he)
        · rw [hFR0]; exact WrB
      | cons j1 rest =>
        have hfirst : SB.getD (fr + x).toNat 0 = UInt32.ofNat j1 := by rw [hchild, hkR]; rfl
        have hj1 := hkid true j1 (by rw [hkR]; exact List.mem_cons_self)
        have hFR' : flatN kd f (j1 :: rest) ((if decide (r < l) = true then l else r) + 1).toNat
            l.toNat = FR := by rw [hl1, hFR, hkR]
        obtain ⟨S', k', x', r', l', st', eq, hk', Fr, Wr, _, exR, _⟩ :=
          walk_list env f ih x.toNat (Nat.le_of_lt hx) true
            ((if decide (r < l) = true then l else r) + 1) l (by rw [hl1]; omega)
            rest j1 (SB.setIfInBounds (fr + x).toNat r) (kA + 1) (SB.getD (fr + x).toNat 0)
            (by rw [hfirst]; exact ofNat_toNat_lt j1 (by omega))
            (by have := env.link x.toNat true (Nat.le_of_lt hx); rw [hkR] at this; exact this)
            (fun c hc => hkid true c (by rw [hkR]; exact hc))
            (by rw [hFR']; exact pFR) (by rw [hFR']; exact hxFR') (by rw [hFR', hk1]; omega)
            (by rw [Array.size_setIfInBounds, hSBsz]; exact hSAsz)
            (fun i hi => by rw [hfx, getD_set, if_neg (by omega)]; exact hNXB i hi)
            (by
              rw [hFR', hfx]
              intro e he
              have h1 := hxFR' e he
              have h2 := hltR e he
              have hA := FrA.heads e.1 h2 (fun a ha => by
                rcases List.mem_cons.mp ha with rfl | ha
                · exact fun h => h1 h.symm
                · exact hLR a ha e he)
              rw [getD_set, if_neg (by omega), getD_set, if_neg (by omega),
                hSBget _ (by omega) (by omega) (by omega),
                hSBget _ (by omega) (by omega) (by omega), hA.1, hA.2]
              exact hpr e (List.mem_append_right _ (List.mem_cons_of_mem _ he)))
        rw [hFR'] at eq hk' Fr Wr
        obtain ⟨hx', hr', hl', hst'⟩ := exR rfl hx
        have hxe : x' = x := UInt32.toNat.inj hx'
        rw [hfx, getD_set, if_pos ⟨rfl, by rw [hSBsz]; omega⟩] at hr'
        subst hxe hr' hl' hst'
        have Frs : ∀ kk, kk ≤ kA.toNat + 1 → Frame nodes.size kk [(x'.toNat, r'.toNat, l'.toNat)] SB
            (SB.setIfInBounds (fr + x').toNat r') := by
          intro kk hkk
          rw [hfx]
          exact frame_set nodes.size kk [(x'.toNat, r'.toNat, l'.toNat)] SB
            (nodes.size + 1 + x'.toNat) r' (Or.inl (by omega))
            (fun y hy hW => ⟨by omega, fun h => hW _ List.mem_cons_self (by omega)⟩)
            (fun i hi => by omega)
        refine ⟨S', k', fun fuel => ?_, by rw [hk', hk1], ?_, ?_⟩
        · have := walk_step1_down nodes SA N fr nx out outr outl kA x' r' l'
            (fuel + 1 + 3 * FR.length) (by rw [← hSB, hfirst]; exact ofNat_ne_none j1 (by omega))
          rw [← hSB] at this
          rw [show fuel + 3 * FR.length + 2 = fuel + 1 + 3 * FR.length + 1 by omega, this, eq]
        · exact (FrB.trans (Frs kA.toNat (by omega)) (Nat.le_refl _) (Nat.le_refl _)
              (fun e he => absurd he List.not_mem_nil) (fun e he => he)).trans Fr (Nat.le_refl _)
            (by rw [hk1]; omega)
            (fun e he => by rw [List.mem_singleton] at he; rw [he]; exact List.mem_cons_self)
            (fun e he => List.mem_cons_of_mem _ he)
        · have hw : Wrote nodes kA.toNat ([(x'.toNat, r'.toNat, l'.toNat)] ++ FR) S' :=
            ((WrB.frame (Frs (kA.toNat + 1) (Nat.le_refl _)) (Nat.le_refl _)).frame Fr
              (by rw [hk1]; exact Nat.le_refl _)).append (by rw [hk1] at Wr; exact Wr)
          exact hw
    obtain ⟨S', k', eqB, hk', FrC, WrC⟩ := ph2
    refine ⟨S', k', fun fuel => ?_, ?_, ?_, ?_⟩
    · rw [show fuel + 3 * (FL ++ (x.toNat, r.toNat, l.toNat) :: FR).length =
          (fuel + 3 * FR.length + 2) + 3 * FL.length + 1 by
        rw [List.length_append, List.length_cons]; omega, eqA, eqB]
    · rw [hk', hkA, List.length_append, List.length_cons]; omega
    · exact FrA.trans FrC (Nat.le_refl _) (by omega)
        (fun e he => by
          rcases List.mem_cons.mp he with rfl | he
          · exact List.mem_append_right _ List.mem_cons_self
          · exact List.mem_append_left _ he)
        (fun e he => List.mem_append_right _ he)
    · exact (WrA.frame FrC (by omega)).append (by rw [← hkA]; exact WrC)

/-! ## The walk from the root -/

/-- **The whole walk**, entered at the first child of the root with
columns `(1, 0)`: when the subtree of every child of the root fits depth
`f`, the entries are distinct and they fit the output columns, the loop
ends in state 3 having written the entries of the root's children's walks,
in order, to the three output columns. `3 * entries + 1` iterations. -/
theorem walk_root {nodes : Array SeqNode} {kd : Nat → Bool → List Nat} {g : Nat → UInt32}
    {N fr nx out outr outl : UInt32} (env : WalkEnv nodes kd g N fr nx out outr outl) (f : Nat)
    (hf : f < 2 ^ 31) (j : Nat) (rest : List Nat) (hroot : kd nodes.size true = j :: rest)
    (hfit : ∀ c, c ∈ kd nodes.size true → FitsN kd f c)
    (hpw : (flatN kd f (kd nodes.size true) 1 0).Pairwise NeI)
    (hlen : (flatN kd f (kd nodes.size true) 1 0).length ≤ nodes.size)
    (S : Array UInt32) (hS : 6 * nodes.size + 2 ≤ S.size)
    (hNX : ∀ j, j < nodes.size → S.getD (2 * nodes.size + 2 + j) 0 = g j)
    (hpr : ∀ y, y < nodes.size → S.getD y 0 = firstW (kd y false) ∧
      S.getD (nodes.size + 1 + y) 0 = firstW (kd y true))
    (x : UInt32) (hx : x.toNat = j) (fuel : Nat)
    (hfuel : 3 * (flatN kd f (kd nodes.size true) 1 0).length + 1 ≤ fuel) :
    ∃ (S' : Array UInt32) (k' x' r' l' : UInt32),
      seq_index.loop3 nodes S N fr nx out outr outl 0 x 1 0 0 fuel = some (S', k', x', r', l', 3) ∧
      k'.toNat = (flatN kd f (kd nodes.size true) 1 0).length ∧ S'.size = S.size ∧
      Wrote nodes 0 (flatN kd f (kd nodes.size true) 1 0) S' := by
  have h1 : (1 : UInt32).toNat = 1 := rfl
  have h0 : (0 : UInt32).toNat = 0 := rfl
  have hkdlt : ∀ p s c, c ∈ kd p s → c < nodes.size := fun p s c hc => (env.kid p s c hc).1
  have hlt : ∀ e, e ∈ flatN kd f (kd nodes.size true) 1 0 → e.1 < nodes.size :=
    fun e he => flatN_lt kd nodes.size hkdlt f _ _ _ (fun c hc => hkdlt _ _ c hc) e he
  rw [hroot] at hfit hpw hlen hlt hfuel ⊢
  obtain ⟨S', k', x', r', l', st', eq, hk', Fr, Wr, _, _, exRoot⟩ :=
    walk_list env f (walk_node env f) nodes.size (Nat.le_refl _) true 1 0
      (by rw [h1, h0]; omega) rest j S 0 x hx
      (by have := env.link nodes.size true (Nat.le_refl _); rw [hroot] at this; exact this)
      (fun c hc => ⟨hkdlt _ _ c (by rw [hroot]; exact hc), (env.kid _ _ c (by rw [hroot]; exact hc)).2,
        hfit c hc⟩)
      hpw (fun e he h => by have := hlt e he; omega) (by rw [h1, h0]; omega) hS hNX
      (fun e he => hpr e.1 (hlt e he))
  have hst := exRoot rfl rfl
  subst hst
  rw [h1, h0] at eq hk' Wr
  refine ⟨S', k', x', r', l', ?_, by rw [hk']; omega, Fr.size, Wr⟩
  obtain ⟨fuel0, rfl⟩ : ∃ fuel0, fuel = (fuel0 + 1) + 3 * (flatN kd f (j :: rest) 1 0).length :=
    ⟨fuel - 3 * (flatN kd f (j :: rest) 1 0).length - 1, by omega⟩
  rw [eq, walk_step3]

end Oak.Stdlib.Crdt.SeqRefinement
