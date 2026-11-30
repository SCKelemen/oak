import Oak.Stdlib.CrdtSeqShapeRefinement

/-!
# Oak.Stdlib.CrdtSeqLinkRefinement — the child lists `seq_index` threads through its scratch

The first two loops of the extracted `seq_index` (`CrdtExtracted.lean`;
source `stdlib/crdt_seq.oak`): the scratch is cleared, then every node is
linked under its parent.

* `kidsFrom nodes i pid s`: the array positions from `i` on of the children
  of the id `pid` on side `s`, in array order. The children of the model
  (`children`) are the nodes at `kidsFrom nodes 0` (`children_kids`).
  `idOf nodes p` is the id of position `p`, and 0 (the root) for
  `p = len(nodes)`.
* `Linked nodes S i`: for every position `p` up to `len(nodes)` and each
  side, the scratch `S` holds the list `kidsFrom nodes i (idOf nodes p) s`:
  the first-child word of `p` is the first position of the list
  (`SEQ_NONE` when it is empty), and the next-sibling word of each
  position of the list is the next position, the last one holding `p` with
  bit 31 set (`Chained`).
* **`seq_index_links`**: on a valid state, with a scratch of at least
  `6 * len(nodes) + 2` words, the two loops end with every node linked
  (`Linked nodes S 0`) and the flag `closed` still true. A valid state is
  closed, so the loop never meets an absent parent.
-/

set_option autoImplicit false
set_option maxRecDepth 8000

namespace Oak.Stdlib.Crdt.SeqRefinement

open Oak.Stdlib.Crdt.MergeRefinement
open Oak.Stdlib.Crdt.MutatorRefinement

theorem add_toNat (a b : UInt32) (h : a.toNat + b.toNat < 2 ^ 32) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt32.toNat_add]; exact Nat.mod_eq_of_lt h

theorem ofNat_toNat_lt (j : Nat) (h : j < 2 ^ 32) : (UInt32.ofNat j).toNat = j := by
  rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt h

/-! ## The child lists by array position -/

/-- The id of array position `p`; the root's id 0 for `p = len(nodes)`. -/
def idOf (nodes : Array SeqNode) (p : Nat) : UInt64 := if p < nodes.size then idAt nodes p else 0

/-- The positions from `i` on of the children of `pid` on side `s`. -/
def kidsFrom (nodes : Array SeqNode) (i : Nat) (pid : UInt64) (s : Bool) : List Nat :=
  (List.range' i (nodes.size - i)).filter
    (fun j => (nodes.getD j default).parent == pid && isRight (nodes.getD j default) == s)

theorem mem_kidsFrom (nodes : Array SeqNode) (i : Nat) (pid : UInt64) (s : Bool) (j : Nat) :
    j ∈ kidsFrom nodes i pid s ↔ i ≤ j ∧ j < nodes.size ∧
      (nodes.getD j default).parent = pid ∧ isRight (nodes.getD j default) = s := by
  unfold kidsFrom
  rw [List.mem_filter, List.mem_range'_1, Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨h1, by omega, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h1, by omega⟩, h3, h4⟩

theorem kidsFrom_step (nodes : Array SeqNode) (j : Nat) (hj : j < nodes.size) (pid : UInt64)
    (s : Bool) :
    kidsFrom nodes j pid s =
      if ((nodes.getD j default).parent == pid && isRight (nodes.getD j default) == s) = true
      then j :: kidsFrom nodes (j + 1) pid s else kidsFrom nodes (j + 1) pid s := by
  unfold kidsFrom
  rw [show nodes.size - j = (nodes.size - (j + 1)) + 1 by omega, List.range'_succ, List.filter_cons]

theorem kidsFrom_size (nodes : Array SeqNode) (pid : UInt64) (s : Bool) :
    kidsFrom nodes nodes.size pid s = [] := by
  unfold kidsFrom
  rw [Nat.sub_self]
  rfl

theorem toList_range (nodes : Array SeqNode) :
    nodes.toList = (List.range nodes.size).map (fun j => nodes.getD j default) := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < nodes.size
  · rw [toList_getD nodes i hi]
    simp [hi]
  · rw [List.getElem?_eq_none (by rw [Array.length_toList]; omega),
      List.getElem?_eq_none (by simp; omega)]

/-- The children of the model are the nodes at the child positions. -/
theorem children_kids (nodes : Array SeqNode) (pid : UInt64) (s : Bool) :
    children nodes pid s = (kidsFrom nodes 0 pid s).map (fun j => nodes.getD j default) := by
  unfold children kidsFrom
  rw [toList_range, List.filter_map, Nat.sub_zero, ← List.range_eq_range']
  rfl

theorem idOf_inj {nodes : Array SeqNode} {vv : Array UInt64} (hv : SeqValid nodes vv) (p p' : Nat)
    (hp : p ≤ nodes.size) (hp' : p' ≤ nodes.size) (h : idOf nodes p = idOf nodes p') : p = p' := by
  unfold idOf at h
  by_cases h1 : p < nodes.size <;> by_cases h2 : p' < nodes.size
  · rw [if_pos h1, if_pos h2] at h
    exact hv.sorted.inj p p' h1 h2 h
  · rw [if_pos h1, if_neg h2] at h
    exact absurd h (nodeOk_id_ne _ (hv.node p h1))
  · rw [if_neg h1, if_pos h2] at h
    exact absurd h.symm (nodeOk_id_ne _ (hv.node p' h2))
  · omega

/-! ## The links -/

/-- The first-child word of a list of positions. -/
def firstW : List Nat → UInt32
  | [] => SEQ_NONE
  | j :: _ => UInt32.ofNat j

/-- The next-sibling word before a list of positions: the next position,
or the parent `p` with bit 31 set after the last sibling. -/
def nextW (p : Nat) : List Nat → UInt32
  | [] => UInt32.ofNat p ||| SEQ_GONE
  | j :: _ => UInt32.ofNat j

/-- The next-sibling words `g` thread the list under `p`. -/
def Chained (g : Nat → UInt32) (p : Nat) : List Nat → Prop
  | [] => True
  | j :: rest => g j = nextW p rest ∧ Chained g p rest

theorem Chained.congr {g g' : Nat → UInt32} {p : Nat} : ∀ {L : List Nat},
    (∀ j, j ∈ L → g' j = g j) → Chained g p L → Chained g' p L := by
  intro L
  induction L with
  | nil => intro _ _; trivial
  | cons j rest ih =>
    intro h hc
    exact ⟨by rw [h j List.mem_cons_self]; exact hc.1,
      ih (fun j' hj' => h j' (List.mem_cons_of_mem _ hj')) hc.2⟩

/-- The scratch word that heads the list of `p` on a side. -/
def headAddr (n : Nat) (s : Bool) (p : Nat) : Nat := if s then n + 1 + p else p

theorem headAddr_lt (n : Nat) (s : Bool) (p : Nat) (hp : p ≤ n) : headAddr n s p < 2 * n + 2 := by
  unfold headAddr; cases s <;> simp <;> omega

theorem headAddr_inj (n : Nat) (s s' : Bool) (p p' : Nat) (hp : p ≤ n) (hp' : p' ≤ n)
    (h : headAddr n s p = headAddr n s' p') : p = p' ∧ s = s' := by
  unfold headAddr at h
  cases s <;> cases s' <;> simp at h <;> first | exact ⟨by omega, rfl⟩ | omega

/-- **The scratch holds the child lists of the positions from `i` on.** -/
structure Linked (nodes : Array SeqNode) (S : Array UInt32) (i : Nat) : Prop where
  first : ∀ p s, p ≤ nodes.size →
    S.getD (headAddr nodes.size s p) 0 = firstW (kidsFrom nodes i (idOf nodes p) s)
  chain : ∀ p s, p ≤ nodes.size →
    Chained (fun j => S.getD (2 * nodes.size + 2 + j) 0) p (kidsFrom nodes i (idOf nodes p) s)

theorem ofNat_ne_none (j : Nat) (h : j < 2 ^ 32 - 1) : UInt32.ofNat j ≠ SEQ_NONE := by
  intro he
  have := congrArg UInt32.toNat he
  rw [ofNat_toNat_lt j (by omega)] at this
  have h2 : SEQ_NONE.toNat = 4294967295 := rfl
  omega

/-- Linking position `j` under its parent's position `p`. -/
theorem link_step {nodes : Array SeqNode} {vv : Array UInt64} (hv : SeqValid nodes vv)
    (hsm : 6 * nodes.size + 2 < 2 ^ 32) (S : Array UInt32) (hS : 3 * nodes.size + 2 ≤ S.size)
    (j : Nat) (hj : j < nodes.size) (p : Nat) (hp : p ≤ nodes.size)
    (hpid : idOf nodes p = (nodes.getD j default).parent) (hL : Linked nodes S (j + 1))
    (v : UInt32)
    (hval : v = if (S.getD (headAddr nodes.size (isRight (nodes.getD j default)) p) 0 == SEQ_NONE) =
        true then UInt32.ofNat p ||| SEQ_GONE
      else S.getD (headAddr nodes.size (isRight (nodes.getD j default)) p) 0) :
    Linked nodes ((S.setIfInBounds (2 * nodes.size + 2 + j) v).setIfInBounds
      (headAddr nodes.size (isRight (nodes.getD j default)) p) (UInt32.ofNat j)) j := by
  have ha0 := headAddr_lt nodes.size (isRight (nodes.getD j default)) p hp
  have hfirst0 := hL.first p (isRight (nodes.getD j default)) hp
  have hv' : v = nextW p (kidsFrom nodes (j + 1) (idOf nodes p) (isRight (nodes.getD j default))) := by
    rw [hval, hfirst0]
    cases hk : kidsFrom nodes (j + 1) (idOf nodes p) (isRight (nodes.getD j default)) with
    | nil => rfl
    | cons j' rest =>
      have hmem : j' ∈ kidsFrom nodes (j + 1) (idOf nodes p) (isRight (nodes.getD j default)) := by
        rw [hk]; exact List.mem_cons_self
      rw [mem_kidsFrom] at hmem
      show (if (UInt32.ofNat j' == SEQ_NONE) = true then _ else UInt32.ofNat j') = UInt32.ofNat j'
      rw [if_neg (by rw [beq_iff_eq]; exact ofNat_ne_none j' (by omega))]
  have hmatch : ∀ p' s', p' ≤ nodes.size →
      (((nodes.getD j default).parent == idOf nodes p' && isRight (nodes.getD j default) == s') =
        true ↔ p' = p ∧ s' = isRight (nodes.getD j default)) := by
    intro p' s' hp'
    rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨idOf_inj hv p' p hp' hp (by rw [hpid, h1]), h2.symm⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨hpid.symm, rfl⟩
  have hg : ∀ j', j < j' → ((S.setIfInBounds (2 * nodes.size + 2 + j) v).setIfInBounds
      (headAddr nodes.size (isRight (nodes.getD j default)) p) (UInt32.ofNat j)).getD
        (2 * nodes.size + 2 + j') 0 = S.getD (2 * nodes.size + 2 + j') 0 := by
    intro j' hj'
    rw [getD_set, if_neg (by omega), getD_set, if_neg (by omega)]
  constructor
  · intro p' s' hp'
    rw [kidsFrom_step nodes j hj]
    by_cases hm : p' = p ∧ s' = isRight (nodes.getD j default)
    · rw [if_pos ((hmatch p' s' hp').mpr hm), hm.1, hm.2, getD_set,
        if_pos ⟨rfl, by rw [Array.size_setIfInBounds]; omega⟩]
      rfl
    · rw [if_neg (fun h => hm ((hmatch p' s' hp').mp h))]
      have hne : headAddr nodes.size (isRight (nodes.getD j default)) p ≠
          headAddr nodes.size s' p' := by
        intro he
        have := headAddr_inj _ _ _ _ _ hp hp' he
        exact hm ⟨this.1.symm, this.2.symm⟩
      have hlt := headAddr_lt nodes.size s' p' hp'
      rw [getD_set, if_neg (fun h => hne h.1), getD_set, if_neg (by omega)]
      exact hL.first p' s' hp'
  · intro p' s' hp'
    rw [kidsFrom_step nodes j hj]
    have hrest : Chained (fun j' => ((S.setIfInBounds (2 * nodes.size + 2 + j) v).setIfInBounds
        (headAddr nodes.size (isRight (nodes.getD j default)) p) (UInt32.ofNat j)).getD
          (2 * nodes.size + 2 + j') 0) p' (kidsFrom nodes (j + 1) (idOf nodes p') s') := by
      refine Chained.congr (fun j' hj' => ?_) (hL.chain p' s' hp')
      rw [mem_kidsFrom] at hj'
      exact hg j' (by omega)
    by_cases hm : p' = p ∧ s' = isRight (nodes.getD j default)
    · rw [if_pos ((hmatch p' s' hp').mpr hm)]
      refine ⟨?_, hrest⟩
      show ((S.setIfInBounds (2 * nodes.size + 2 + j) v).setIfInBounds _ _).getD _ 0 = _
      rw [getD_set, if_neg (by omega), getD_set, if_pos ⟨rfl, by omega⟩, hv', hm.1, hm.2]
    · rw [if_neg (fun h => hm ((hmatch p' s' hp').mp h))]
      exact hrest

/-! ## The two loops -/

/-- The clearing loop of `seq_index`. -/
theorem seq_index_loop1 (nx : UInt32) (fuel : Nat) : ∀ (S : Array UInt32) (i : UInt32),
    i.toNat ≤ nx.toNat → nx.toNat - i.toNat < fuel →
    ∃ S', seq_index.loop1 S nx i fuel = some (S', nx) ∧ S'.size = S.size ∧
      ∀ p, S'.getD p 0 =
        if i.toNat ≤ p ∧ p < nx.toNat ∧ p < S.size then SEQ_NONE else S.getD p 0 := by
  induction fuel with
  | zero => intro S i _ hf; omega
  | succ fuel ih =>
    intro S i hi hf
    unfold seq_index.loop1
    by_cases hlt : i < nx
    · have hlt' := UInt32.lt_iff_toNat_lt.mp hlt
      simp only [decide_eq_true hlt, ↓reduceIte]
      have hi1 := toNat_succ i (by have := nx.toNat_lt; omega)
      obtain ⟨S', heq, hsz, hread⟩ := ih (S.setIfInBounds i.toNat SEQ_NONE) (i + 1)
        (by omega) (by omega)
      refine ⟨S', heq, by rw [hsz, Array.size_setIfInBounds], fun p => ?_⟩
      rw [hread p, hi1, Array.size_setIfInBounds, getD_set]
      by_cases hp : i.toNat + 1 ≤ p ∧ p < nx.toNat ∧ p < S.size
      · rw [if_pos hp, if_pos ⟨by omega, hp.2⟩]
      · rw [if_neg hp]
        by_cases hpi : i.toNat = p ∧ i.toNat < S.size
        · rw [if_pos hpi, if_pos ⟨by omega, by omega, by omega⟩]
        · rw [if_neg hpi, if_neg (by omega)]
    · have hge : nx.toNat ≤ i.toNat := Nat.le_of_not_lt (fun h => hlt (UInt32.lt_iff_toNat_lt.mpr h))
      have hie : i = nx := UInt32.toNat.inj (by omega)
      simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]
      refine ⟨S, by rw [hie]; rfl, rfl, fun p => ?_⟩
      rw [if_neg (by omega)]


/-- The linking loop of `seq_index` on a valid state: it reaches position 0
with every node linked and `closed` true. -/
theorem seq_index_loop2 {nodes : Array SeqNode} {vv : Array UInt64} (hv : SeqValid nodes vv)
    (hsm : 6 * nodes.size + 2 < 2 ^ 32) (N fr nx : UInt32) (hN : N.toNat = nodes.size)
    (hfr : fr.toNat = nodes.size + 1) (hnx : nx.toNat = 2 * nodes.size + 2) (fuel : Nat) :
    ∀ (S : Array UInt32) (i : UInt32), i.toNat ≤ nodes.size → 3 * nodes.size + 2 ≤ S.size →
    Linked nodes S i.toNat → nodes.size + i.toNat < fuel →
    ∃ S', seq_index.loop2 nodes S N fr nx i true fuel = some (S', 0, true) ∧ S'.size = S.size ∧
      Linked nodes S' 0 := by
  induction fuel with
  | zero => intro S i _ _ _ hf; omega
  | succ fuel ih =>
    intro S i hi hS hL hf
    unfold seq_index.loop2
    by_cases hi0 : i = 0
    · subst hi0
      refine ⟨S, ?_, rfl, hL⟩
      simp
    · have hpos : 0 < i.toNat := by
        apply Nat.pos_of_ne_zero
        intro h
        exact hi0 (UInt32.toNat.inj h)
      have hgt : decide (i > 0) = true := decide_eq_true (UInt32.lt_iff_toNat_lt.mpr hpos)
      have hj : (i - 1).toNat = i.toNat - 1 := toNat_pred i hpos
      have hjn : (i - 1).toNat < nodes.size := by omega
      simp only [hgt, Bool.true_and, ↓reduceIte, seq_is_right_eq, Option.bind_eq_bind,
        Option.bind_some, Option.pure_def]
      -- the parent's position
      obtain ⟨p, hpeq, hple, hpid, hroot⟩ : ∃ p : UInt32,
          (if ((nodes.getD (i - 1).toNat default).parent == 0) = true then some N
            else if ((i - 1) != 0 && (nodes.getD (i - 1 - 1).toNat default).id_ ==
                (nodes.getD (i - 1).toNat default).parent) = true then some (i - 1 - 1)
              else seq_find nodes (nodes.getD (i - 1).toNat default).parent fuel) = some p ∧
            p.toNat ≤ nodes.size ∧
            idOf nodes p.toNat = (nodes.getD (i - 1).toNat default).parent ∧
            (p.toNat = nodes.size → (nodes.getD (i - 1).toNat default).parent = 0) := by
        by_cases hp0 : (nodes.getD (i - 1).toNat default).parent = 0
        · refine ⟨N, ?_, by omega, ?_, fun _ => hp0⟩
          · rw [if_pos (by rw [beq_iff_eq]; exact hp0)]
          · unfold idOf
            rw [if_neg (by omega), hp0]
        · rw [if_neg (by rw [beq_iff_eq]; exact hp0)]
          by_cases hprev : ((i - 1) != 0 && (nodes.getD (i - 1 - 1).toNat default).id_ ==
              (nodes.getD (i - 1).toNat default).parent) = true
          · rw [if_pos hprev]
            rw [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hprev
            have h1 : 0 < (i - 1).toNat := by
              apply Nat.pos_of_ne_zero
              intro h
              exact hprev.1 (UInt32.toNat.inj h)
            have h2 : (i - 1 - 1).toNat = (i - 1).toNat - 1 := toNat_pred (i - 1) h1
            refine ⟨i - 1 - 1, rfl, by omega, ?_, fun h => by omega⟩
            unfold idOf
            rw [if_pos (by omega)]
            exact hprev.2
          · rw [if_neg hprev]
            obtain ⟨r, hreq, hrle, hrid, hrheld⟩ := seq_find_spec nodes (by omega)
              (nodes.getD (i - 1).toNat default).parent fuel (by omega)
            have hrlt : r.toNat < nodes.size :=
              hrheld hv.sorted ((hv.parent (i - 1).toNat hjn).resolve_left hp0)
            refine ⟨r, hreq, hrle, ?_, fun h => by omega⟩
            unfold idOf
            rw [if_pos hrlt]
            exact hrid hrlt
      rw [hpeq]
      simp only [Option.bind_some]
      have hnot : (p == N && (nodes.getD (i - 1).toNat default).parent != 0) = false := by
        rw [Bool.and_eq_false_iff]
        by_cases hpn : p.toNat = nodes.size
        · exact Or.inr (by rw [hroot hpn]; rfl)
        · exact Or.inl (by
            rw [beq_eq_false_iff_ne]
            intro h
            rw [h, hN] at hpn
            exact hpn rfl)
      rw [hnot]
      simp only [Bool.false_eq_true, ↓reduceIte, Option.bind_some]
      have hhead : (if isRight (nodes.getD (i - 1).toNat default) = true then fr + p else p).toNat =
          headAddr nodes.size (isRight (nodes.getD (i - 1).toNat default)) p.toNat := by
        unfold headAddr
        cases isRight (nodes.getD (i - 1).toNat default) with
        | false => rfl
        | true =>
          simp only [↓reduceIte]
          rw [add_toNat fr p (by omega), hfr]
      have hnxj : (nx + (i - 1)).toNat = 2 * nodes.size + 2 + (i - 1).toNat := by
        rw [add_toNat nx (i - 1) (by omega), hnx]
      rw [hhead, hnxj]
      have hstep := link_step hv hsm S hS (i - 1).toNat hjn p.toNat hple hpid
        (by rw [show (i - 1).toNat + 1 = i.toNat by omega]; exact hL)
        (if (S.getD (headAddr nodes.size (isRight (nodes.getD (i - 1).toNat default)) p.toNat) 0 ==
            SEQ_NONE) = true then p ||| SEQ_GONE
          else S.getD (headAddr nodes.size (isRight (nodes.getD (i - 1).toNat default)) p.toNat) 0)
        (by rw [UInt32.ofNat_toNat])
      rw [UInt32.ofNat_toNat] at hstep
      obtain ⟨S', heq, hsz, hL'⟩ := ih _ (i - 1) (by omega)
        (by rw [Array.size_setIfInBounds, Array.size_setIfInBounds]; exact hS) hstep (by omega)
      exact ⟨S', heq, by rw [hsz, Array.size_setIfInBounds, Array.size_setIfInBounds], hL'⟩

/-- **The first two loops of `seq_index`**: on a valid state, with a
scratch of at least `6 * len(nodes) + 2` words, the scratch ends holding
the child lists of every position and of the root, and `closed` is true. -/
theorem seq_index_links {nodes : Array SeqNode} {vv : Array UInt64} (hv : SeqValid nodes vv)
    (hsm : 6 * nodes.size + 2 < 2 ^ 32) (N fr nx : UInt32) (hN : N.toNat = nodes.size)
    (hfr : fr.toNat = nodes.size + 1) (hnx : nx.toNat = 2 * nodes.size + 2) (S : Array UInt32)
    (hS : 6 * nodes.size + 2 ≤ S.size) (fuel : Nat) (hf : 2 * nodes.size + 2 < fuel) :
    ∃ S1 S2, seq_index.loop1 S nx 0 fuel = some (S1, nx) ∧
      seq_index.loop2 nodes S1 N fr nx N true fuel = some (S2, 0, true) ∧ S2.size = S.size ∧
      Linked nodes S2 0 := by
  obtain ⟨S1, heq1, hsz1, hread1⟩ := seq_index_loop1 nx fuel S 0 (Nat.zero_le _)
    (by rw [hnx]; exact hf)
  have hL1 : Linked nodes S1 N.toNat := by
    rw [hN]
    constructor
    · intro p s hp
      have := headAddr_lt nodes.size s p hp
      rw [kidsFrom_size, hread1, if_pos ⟨Nat.zero_le _, by omega, by omega⟩]
      rfl
    · intro p s hp
      rw [kidsFrom_size]
      trivial
  obtain ⟨S2, heq2, hsz2, hL2⟩ := seq_index_loop2 hv hsm N fr nx hN hfr hnx fuel S1 N (by omega)
    (by omega) hL1 (by omega)
  exact ⟨S1, S2, heq1, heq2, by rw [hsz2, hsz1], hL2⟩

end Oak.Stdlib.Crdt.SeqRefinement
