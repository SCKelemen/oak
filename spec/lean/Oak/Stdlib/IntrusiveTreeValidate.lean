import Oak.Stdlib.IntrusiveTreeColoring

/-!
# Oak.Stdlib.IntrusiveTreeValidate — the tree validators decide the invariants

`tree_validate` and `rb_validate` (`stdlib/intrusive_tree.oak`) are the
runtime checks of the intrusive tree. This file proves, for every hook
array of fewer than `2 ^ 32` hooks (the bound of a span length), that the
extracted validators return true exactly when the invariants of
`IntrusiveTreeRefinement.lean` and `IntrusiveTreeColoring.lean` hold.

## What is proved

1. `tree_validate_decides`: with fuel `3 * size + 5` (the step limit of the
   walk), `tree_validate` returns, leaves the hook array unchanged, and
   returns true exactly when some tree `t` is `Valid`: `Tree ns h t`,
   `Sorted ns t`, `FirstCached ns h t`, the header's key is the number of
   elements, the header's balance word and count are 0, and `CountedWrap
   ns t` — the count equation `count = weight + left.count + right.count`
   at every hook in `u32` arithmetic, which is what the code checks.
   `tree_validate_sound` (any fuel) and `tree_validate_complete` (fuel more
   than three steps per element) are the two directions.
2. `rb_validate_decides`: with the same fuel, `rb_validate` returns true
   exactly when some tree is `Valid` and `RedBlack`.
3. The gap to the non-overflowing count invariant, exactly:
   `counted_iff_wrap` and `Valid.counted_iff` — on a valid tree, `Counted`
   holds if and only if the total weight is below `2 ^ 32`. The gap is
   real: `gap_accepted` evaluates `rb_validate` to true on two hooks of
   weight `2 ^ 31` (`gapNodes`), and `gap_not_counted` shows no tree of
   that hook array is `Counted`.

## How

The walk is a three-state traversal by parent links. `vstep`/`run` restate
the extracted loop as a step function (`loop_eq`). Soundness
(`walk_sound`) is by strong induction on the fuel: an accepting run from
the arrival at a hook has walked a subtree whose links, parent links, key
order and count equations it checked. A hook whose right link repeats its
left link sends the walk around the same subtree forever; the induction
shows such a run never accepts, so the step limit is not needed for
soundness, only for termination (`run_total`). That no hook occurs twice
(`nodup_of_split`) follows from the parent links and from the left and
right links of every hook being different. Completeness (`walk_complete`)
is by induction on the tree: three steps per hook, within the limit
because a well-formed tree has fewer hooks than the array
(`Tree.length_lt`). For `rb_validate`, `rb_walk` follows the in-order loop
through a subtree in its context, and `chk_iff` shows the per-hook checks
(a red hook has black children; every hook with a missing child has the
same number of black hooks up to the root) are `Colored`.
-/

namespace Oak.Stdlib.Intrusive.TreeValidate

open Oak.Stdlib.Intrusive.TreeRefinement
open Oak.Stdlib.Intrusive.TreeColoring

/-! ## Lists of hook indices -/

/-- Distinct hook indices below `n` are at most `n`. -/
theorem length_le_of_bounded : ∀ (n : Nat) (l : List UInt32), l.Nodup →
    (∀ j ∈ l, j.toNat < n) → l.length ≤ n := by
  intro n
  induction n with
  | zero =>
    intro l _ hb
    cases l with
    | nil => simp
    | cons a l => exact absurd (hb a (by simp)) (by omega)
  | succ n ih =>
    intro l hn hb
    by_cases hex : ∃ a ∈ l, a.toNat = n
    · obtain ⟨a, ha, han⟩ := hex
      obtain ⟨l1, l2, rfl⟩ := List.append_of_mem ha
      have hn' : (l1 ++ l2).Nodup := hn.sublist (by simp)
      have hle := ih (l1 ++ l2) hn' (fun j hj => by
        have hjl : j ∈ l1 ++ a :: l2 := by
          simp only [List.mem_append, List.mem_cons] at hj ⊢
          rcases hj with e | e
          · exact Or.inl e
          · exact Or.inr (Or.inr e)
        have hja : j ≠ a := by
          intro e
          subst e
          grind
        have h1 := hb j hjl
        have h2 : j.toNat ≠ a.toNat := fun e => hja (UInt32.toNat_inj.mp e)
        omega)
      simp only [List.length_append, List.length_cons] at hle ⊢
      omega
    · have hle := ih l hn (fun j hj => by
        have h1 := hb j hj
        have h2 : j.toNat ≠ n := fun e => hex ⟨j, hj, e⟩
        omega)
      omega

theorem height_le_length : ∀ (t : T), t.height ≤ t.inorder.length := by
  intro t
  induction t with
  | nil => simp [T.height]
  | node l i r ihl ihr =>
    simp only [T.height, T.inorder, List.length_append, List.length_cons]
    omega

/-- A well-formed tree has fewer hooks than the hook array: the header is
not one of them. -/
theorem Tree.length_lt {ns : Array TreeNode} {h : UInt32} {t : T} (ht : Tree ns h t) :
    t.inorder.length < ns.size := by
  have hn : (h :: t.inorder).Nodup := by
    rw [List.nodup_cons]
    exact ⟨fun hm => (shape_mem ht.shape h hm).1 rfl, ht.nodup⟩
  have := length_le_of_bounded ns.size (h :: t.inorder) hn (fun j hj => by
    rw [List.mem_cons] at hj
    rcases hj with rfl | hj
    · exact ht.header
    · exact (shape_mem ht.shape j hj).2)
  simp only [List.length_cons] at this
  omega

/-! ## The count invariant modulo `2 ^ 32` -/

/-- The count invariant as `tree_validate` checks it: at every hook the
stored count is the hook's weight plus the stored counts of its two
children, in `u32` arithmetic (a missing child is the header). -/
def CountedWrap (ns : Array TreeNode) : T → Prop
  | .nil => True
  | .node l i r =>
    (rd ns i).count = (rd ns i).weight + (rd ns (rd ns i).left).count + (rd ns (rd ns i).right).count ∧
      CountedWrap ns l ∧ CountedWrap ns r

theorem counted_iff_wrap {ns : Array TreeNode} {h : UInt32} (h0 : (rd ns h).count = 0) :
    ∀ {t : T} {p x : UInt32}, Shape ns h t p x →
      (TreeRefinement.Counted ns t ↔ CountedWrap ns t ∧ wsum ns t < 4294967296) := by
  intro t
  induction t with
  | nil => intro p x _; simp [TreeRefinement.Counted, CountedWrap, wsum]
  | node l i r ihl ihr =>
    intro p x hs
    simp only [Shape] at hs
    obtain ⟨_, _, _, _, hl, hr⟩ := hs
    have hlt := (rd ns i).count.toNat_lt
    constructor
    · intro hc
      obtain ⟨hci, hcl, hcr⟩ := hc
      have e1 := count_root hl hcl h0
      have e2 := count_root hr hcr h0
      have hw : wsum ns (.node l i r) < 4294967296 := by rw [← hci]; exact hlt
      have hw' := hw
      simp only [wsum] at hw'
      refine ⟨⟨?_, ((ihl hl).mp hcl).1, ((ihr hr).mp hcr).1⟩, hw⟩
      apply UInt32.toNat_inj.mp
      rw [add_toNat (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), hci]
      simp only [wsum]
      omega
    · rintro ⟨⟨hci, hwl, hwr⟩, hw⟩
      have hw' := hw
      simp only [wsum] at hw'
      have hcl := (ihl hl).mpr ⟨hwl, by omega⟩
      have hcr := (ihr hr).mpr ⟨hwr, by omega⟩
      have e1 := count_root hl hcl h0
      have e2 := count_root hr hcr h0
      refine ⟨?_, hcl, hcr⟩
      rw [hci, add_toNat (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]
      simp only [wsum]
      omega

/-! ## No sharing: parent links and distinct children give distinct hooks -/

/-- A hook with a right child has a different left link. -/
def Split (ns : Array TreeNode) (h : UInt32) : T → Prop
  | .nil => True
  | .node l i r => ((rd ns i).right ≠ h → (rd ns i).left ≠ (rd ns i).right) ∧
      Split ns h l ∧ Split ns h r

/-- `Up ns h j k`: following parent links from `j` reaches the header
after exactly `k` steps. -/
inductive Up (ns : Array TreeNode) (h : UInt32) : UInt32 → Nat → Prop
  | top : Up ns h h 0
  | step {j : UInt32} {k : Nat} : j ≠ h → Up ns h (rd ns j).parent k → Up ns h j (k + 1)

theorem Up.unique {ns : Array TreeNode} {h : UInt32} {j : UInt32} {k k' : Nat}
    (a : Up ns h j k) (b : Up ns h j k') : k = k' := by
  induction a generalizing k' with
  | top =>
    cases b with
    | top => rfl
    | step hne _ => exact absurd rfl hne
  | step hne _ ih =>
    cases b with
    | top => exact absurd rfl hne
    | step _ b' => rw [ih b']

/-- The `m`-th ancestor by parent links. -/
def anc (ns : Array TreeNode) : Nat → UInt32 → UInt32
  | 0, j => j
  | m + 1, j => (rd ns (anc ns m j)).parent

theorem shape_up {ns : Array TreeNode} {h : UInt32} : ∀ {t : T} {p x : UInt32} {kp : Nat},
    Shape ns h t p x → Up ns h p kp →
    ∀ j ∈ t.inorder, ∃ m, Up ns h j (kp + 1 + m) ∧ anc ns m j = x := by
  intro t
  induction t with
  | nil => intro p x kp _ _ j hj; simp [T.inorder] at hj
  | node l i r ihl ihr =>
    intro p x kp hs hup j hj
    simp only [Shape] at hs
    obtain ⟨rfl, hih, _, hp, hl, hr⟩ := hs
    have hupx : Up ns h x (kp + 1) := Up.step hih (by rw [hp]; exact hup)
    simp only [T.inorder, List.mem_append, List.mem_cons] at hj
    rcases hj with hj | rfl | hj
    · obtain ⟨m, hu, ha⟩ := ihl hl hupx j hj
      refine ⟨m + 1, by rw [show kp + 1 + (m + 1) = kp + 1 + 1 + m by omega]; exact hu, ?_⟩
      simp only [anc, ha]
      cases l with
      | nil => simp [T.inorder] at hj
      | node ll li lr => simp only [Shape] at hl; rw [hl.1]; exact hl.2.2.2.1
    · exact ⟨0, hupx, rfl⟩
    · obtain ⟨m, hu, ha⟩ := ihr hr hupx j hj
      refine ⟨m + 1, by rw [show kp + 1 + (m + 1) = kp + 1 + 1 + m by omega]; exact hu, ?_⟩
      simp only [anc, ha]
      cases r with
      | nil => simp [T.inorder] at hj
      | node rl ri rr => simp only [Shape] at hr; rw [hr.1]; exact hr.2.2.2.1

theorem nodup_of_split {ns : Array TreeNode} {h : UInt32} : ∀ {t : T} {p x : UInt32} {kp : Nat},
    Shape ns h t p x → Up ns h p kp → Split ns h t → t.inorder.Nodup := by
  intro t
  induction t with
  | nil => intro p x kp _ _ _; simp [T.inorder]
  | node l i r ihl ihr =>
    intro p x kp hs hup hsp
    have hs' := hs
    simp only [Shape] at hs
    obtain ⟨rfl, hih, _, hp, hl, hr⟩ := hs
    obtain ⟨hlr, hspl, hspr⟩ := hsp
    have hupx : Up ns h x (kp + 1) := Up.step hih (by rw [hp]; exact hup)
    have hnl := ihl hl hupx hspl
    have hnr := ihr hr hupx hspr
    have hxl : x ∉ l.inorder := by
      intro hm
      obtain ⟨m, hu, _⟩ := shape_up hl hupx x hm
      have := hu.unique hupx
      omega
    have hxr : x ∉ r.inorder := by
      intro hm
      obtain ⟨m, hu, _⟩ := shape_up hr hupx x hm
      have := hu.unique hupx
      omega
    have hdis : ∀ j, j ∈ l.inorder → j ∈ r.inorder → False := by
      intro j hjl hjr
      obtain ⟨m1, hu1, ha1⟩ := shape_up hl hupx j hjl
      obtain ⟨m2, hu2, ha2⟩ := shape_up hr hupx j hjr
      have hm : m1 = m2 := by
        have := hu1.unique hu2
        omega
      subst hm
      have hrh : (rd ns x).right ≠ h := by
        cases r with
        | nil => simp [T.inorder] at hjr
        | node rl ri rr =>
          simp only [Shape] at hr
          rw [hr.1]
          exact hr.2.1
      exact hlr hrh (ha1.symm.trans ha2)
    simp only [T.inorder]
    grind

/-! ## The walk of `tree_validate` as a step function -/

/-- The loop state of `tree_validate`. -/
structure St where
  ok : Bool
  steps : UInt64
  cur : UInt32
  state : UInt32
  count : UInt64
  first : UInt32
  last : UInt64

/-- One iteration of the loop body of `tree_validate`. -/
def vstep (ns : Array TreeNode) (h n : UInt32) (limit : UInt64) (s : St) : St :=
  if s.steps ≥ limit then { s with ok := false }
  else if s.state = 0 then
    if (rd ns s.cur).left = h then { s with steps := s.steps + 1, state := 1 }
    else if (rd ns s.cur).left ≥ n then { s with steps := s.steps + 1, ok := false }
    else if (rd ns (rd ns s.cur).left).parent ≠ s.cur then { s with steps := s.steps + 1, ok := false }
    else { s with steps := s.steps + 1, cur := (rd ns s.cur).left }
  else if s.state = 1 then
    let ok := if s.count > 0 ∧ (rd ns s.cur).key < s.last then false else s.ok
    let first := if s.count = 0 then s.cur else s.first
    if (rd ns s.cur).right = h then
      { ok := ok, steps := s.steps + 1, cur := s.cur, state := 2, count := s.count + 1,
        first := first, last := (rd ns s.cur).key }
    else if (rd ns s.cur).right ≥ n then
      { ok := false, steps := s.steps + 1, cur := s.cur, state := s.state, count := s.count + 1,
        first := first, last := (rd ns s.cur).key }
    else if (rd ns (rd ns s.cur).right).parent ≠ s.cur then
      { ok := false, steps := s.steps + 1, cur := s.cur, state := s.state, count := s.count + 1,
        first := first, last := (rd ns s.cur).key }
    else
      { ok := ok, steps := s.steps + 1, cur := (rd ns s.cur).right, state := 0,
        count := s.count + 1, first := first, last := (rd ns s.cur).key }
  else
    let ok := if (rd ns s.cur).count ≠
        (rd ns s.cur).weight + (rd ns (rd ns s.cur).left).count + (rd ns (rd ns s.cur).right).count
      then false else s.ok
    if (rd ns s.cur).parent = h then { s with ok := ok, steps := s.steps + 1, cur := h }
    else if (rd ns s.cur).parent ≥ n then { s with ok := false, steps := s.steps + 1 }
    else
      { s with ok := ok, steps := s.steps + 1, cur := (rd ns s.cur).parent,
               state := if (rd ns (rd ns s.cur).parent).left = s.cur then 1 else 2 }

/-- The loop of `tree_validate` on states. -/
def run (ns : Array TreeNode) (h n : UInt32) (limit : UInt64) : Nat → St → Option St
  | 0, _ => none
  | fuel + 1, s => if s.ok = true ∧ s.cur ≠ h then run ns h n limit fuel (vstep ns h n limit s) else some s

def St.tup (s : St) : Bool × UInt64 × UInt32 × UInt32 × UInt64 × UInt32 × UInt64 :=
  (s.ok, s.steps, s.cur, s.state, s.count, s.first, s.last)

theorem loop_eq (ns : Array TreeNode) (h n : UInt32) (limit : UInt64) : ∀ (fuel : Nat) (s : St),
    tree_validate.loop1 ns h n s.ok limit s.steps s.cur s.state s.count s.first s.last fuel =
      (run ns h n limit fuel s).map St.tup := by
  intro fuel
  induction fuel with
  | zero => intro s; rfl
  | succ fuel ih =>
    intro s
    rcases s with ⟨ok, steps, cur, state, count, first, last⟩
    unfold tree_validate.loop1 run
    simp only [getD_rd]
    by_cases hok : ok = true
    case neg => simp [hok, St.tup]
    by_cases hcur : cur = h
    case pos => simp [hok, hcur, St.tup]
    by_cases hlim : steps ≥ limit
    case pos => simp [hok, hcur, hlim, vstep, ← ih]
    by_cases h0 : state = 0
    case pos =>
      by_cases c1 : (rd ns cur).left = h
      case pos => simp [hok, hcur, hlim, vstep, h0, c1, ← ih]
      by_cases c2 : (rd ns cur).left ≥ n
      case pos => simp [hok, hcur, hlim, vstep, h0, c1, c2, ← ih]
      by_cases c3 : (rd ns (rd ns cur).left).parent = cur
      case pos => simp [hok, hcur, hlim, vstep, h0, c1, c2, c3, ← ih]
      case neg => simp [hok, hcur, hlim, vstep, h0, c1, c2, c3, ← ih]
    by_cases h1 : state = 1
    case pos =>
      by_cases ka : count > 0 <;> by_cases kb : (rd ns cur).key < last <;>
        by_cases k2 : count = 0 <;>
        by_cases c1 : (rd ns cur).right = h <;> by_cases c2 : (rd ns cur).right ≥ n <;>
        by_cases c3 : (rd ns (rd ns cur).right).parent = cur <;>
        simp [hok, hcur, hlim, vstep, h1, ka, kb, k2, c1, c2, c3, ← ih]
    case neg =>
      by_cases k1 : (rd ns cur).count =
          (rd ns cur).weight + (rd ns (rd ns cur).left).count + (rd ns (rd ns cur).right).count <;>
        by_cases c1 : (rd ns cur).parent = h <;> by_cases c2 : (rd ns cur).parent ≥ n <;>
        by_cases c3 : (rd ns (rd ns cur).parent).left = cur <;>
        simp [hok, hcur, hlim, vstep, h0, h1, k1, c1, c2, c3, ← ih]

theorem loop_eq' (ns : Array TreeNode) (h n : UInt32) (limit : UInt64) (fuel : Nat) (ok : Bool)
    (steps : UInt64) (cur state : UInt32) (count : UInt64) (first : UInt32) (last : UInt64) :
    tree_validate.loop1 ns h n ok limit steps cur state count first last fuel =
      (run ns h n limit fuel ⟨ok, steps, cur, state, count, first, last⟩).map St.tup :=
  loop_eq ns h n limit fuel ⟨ok, steps, cur, state, count, first, last⟩

theorem run_ok {ns : Array TreeNode} {h n : UInt32} {limit : UInt64} {fuel : Nat} {s res : St}
    (hrun : run ns h n limit fuel s = some res) (hres : res.ok = true) : s.ok = true := by
  cases fuel with
  | zero => simp [run] at hrun
  | succ fuel =>
    by_cases hok : s.ok = true
    · exact hok
    · have hf : s.ok = false := by simpa using hok
      simp only [run, hf, Bool.false_eq_true, false_and, ↓reduceIte, Option.some.injEq] at hrun
      rw [← hrun, hf] at hres
      exact absurd hres (by simp)

theorem run_step {ns : Array TreeNode} {h n : UInt32} {limit : UInt64} {fuel : Nat} {s res : St}
    (hok : s.ok = true) (hcur : s.cur ≠ h) (hrun : run ns h n limit fuel s = some res) :
    ∃ f, fuel = f + 1 ∧ run ns h n limit f (vstep ns h n limit s) = some res := by
  cases fuel with
  | zero => simp [run] at hrun
  | succ fuel =>
    refine ⟨fuel, rfl, ?_⟩
    simpa [run, hok, hcur] using hrun

theorem run_stop {ns : Array TreeNode} {h n : UInt32} {limit : UInt64} {fuel : Nat} {s res : St}
    (hcur : s.cur = h) (hrun : run ns h n limit fuel s = some res) : res = s := by
  cases fuel with
  | zero => simp [run] at hrun
  | succ fuel => simpa [run, hcur] using hrun.symm

/-! ## What the walk has seen -/

/-- The walk has visited the hooks `vis` in order: it counted them, kept
the first, found their keys non-decreasing, and holds the last key. -/
structure Seen (ns : Array TreeNode) (h : UInt32) (vis : List UInt32) (s : St) : Prop where
  count : s.count.toNat = vis.length
  first : s.first = vis.head?.getD h
  sorted : vis.Pairwise (fun a b => (rd ns a).key ≤ (rd ns b).key)
  le : ∀ j ∈ vis, (rd ns j).key ≤ s.last
  mem : vis ≠ [] → ∃ j ∈ vis, s.last = (rd ns j).key
  bound : s.count.toNat ≤ s.steps.toNat

theorem Seen.congr {ns : Array TreeNode} {h : UInt32} {vis : List UInt32} {s s' : St}
    (hs : Seen ns h vis s) (e1 : s'.count = s.count) (e2 : s'.first = s.first)
    (e3 : s'.last = s.last) (e4 : s.steps.toNat ≤ s'.steps.toNat) : Seen ns h vis s' :=
  ⟨by rw [e1]; exact hs.count, by rw [e2]; exact hs.first, hs.sorted, by rw [e3]; exact hs.le,
    by rw [e3]; exact hs.mem, by rw [e1]; exact Nat.le_trans hs.bound e4⟩

theorem count_pos_iff {c : UInt64} : c > 0 ↔ 0 < c.toNat := by
  rw [gt_iff_lt, UInt64.lt_iff_toNat_lt]
  rfl

theorem count_zero_iff {c : UInt64} : c = 0 ↔ c.toNat = 0 :=
  ⟨fun e => by rw [e]; rfl, fun e => UInt64.toNat_inj.mp e⟩

theorem Seen.visit {ns : Array TreeNode} {h : UInt32} {vis : List UInt32} {s s' : St} {x : UInt32}
    (hs : Seen ns h vis s) (hk : ¬ (s.count > 0 ∧ (rd ns x).key < s.last))
    (e1 : s'.count = s.count + 1) (e2 : s'.first = if s.count = 0 then x else s.first)
    (e3 : s'.last = (rd ns x).key) (e4 : s'.steps.toNat = s.steps.toNat + 1)
    (hb : s.steps.toNat + 1 < 2 ^ 64) : Seen ns h (vis ++ [x]) s' := by
  have hbd := hs.bound
  have hcn := hs.count
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hc : (s.count + 1).toNat = s.count.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  have hkx : vis ≠ [] → s.last ≤ (rd ns x).key := by
    intro hne
    have hpos : s.count > 0 := by
      rw [count_pos_iff, hcn]
      cases vis with
      | nil => exact absurd rfl hne
      | cons a v => simp
    exact UInt64.not_lt.mp (fun hlt => hk ⟨hpos, hlt⟩)
  refine ⟨?_, ?_, ?_, ?_, fun _ => ⟨x, by simp, e3⟩, ?_⟩
  · rw [e1, hc, hcn]; simp
  · rw [e2]
    cases vis with
    | nil =>
      have : s.count = 0 := count_zero_iff.mpr (by rw [hcn]; rfl)
      simp [this]
    | cons a v =>
      have : ¬ s.count = 0 := by
        rw [count_zero_iff, hcn]
        simp
      rw [if_neg this, hs.first]
      simp
  · rw [List.pairwise_append]
    refine ⟨hs.sorted, by simp, ?_⟩
    intro a ha b hb'
    rw [List.mem_singleton] at hb'
    subst hb'
    exact UInt64.le_trans (hs.le a ha) (hkx (List.ne_nil_of_mem ha))
  · intro j hj
    rw [e3]
    rw [List.mem_append, List.mem_singleton] at hj
    rcases hj with hj | rfl
    · exact UInt64.le_trans (hs.le j hj) (hkx (List.ne_nil_of_mem hj))
    · exact UInt64.le_refl _
  · rw [e1, hc, e4]; omega

/-! ## Soundness: an accepting walk spells a tree -/

/-- Where the walk is after it leaves the subtree rooted at `x`. -/
def Left (ns : Array TreeNode) (h x : UInt32) (s' : St) : Prop :=
  ((rd ns x).parent = h → s'.cur = h) ∧
  ((rd ns x).parent ≠ h → (rd ns x).parent.toNat < ns.size ∧ s'.cur = (rd ns x).parent ∧
    s'.state = if (rd ns (rd ns x).parent).left = x then 1 else 2)

theorem steps_succ {steps limit : UInt64} (hlim : ¬ steps ≥ limit) :
    (steps + 1).toNat = steps.toNat + 1 ∧ steps.toNat + 1 < 2 ^ 64 := by
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hl : steps.toNat < limit.toNat := by
    have := UInt64.not_le.mp hlim
    exact UInt64.lt_iff_toNat_lt.mp this
  have := limit.toNat_lt
  rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  exact ⟨rfl, by omega⟩

/-- The step that leaves a hook whose two subtrees are done: it checks
the count equation and climbs. -/
theorem fin_step {ns : Array TreeNode} {h n : UInt32} {limit : UInt64} (hn : n.toNat = ns.size)
    {fuel : Nat} {s res : St} (hok : s.ok = true) (hst : s.state = 2) (hcur : s.cur ≠ h)
    (hrun : run ns h n limit fuel s = some res) (hres : res.ok = true) :
    (rd ns s.cur).count = (rd ns s.cur).weight + (rd ns (rd ns s.cur).left).count +
        (rd ns (rd ns s.cur).right).count ∧
      ∃ f' s', f' < fuel ∧ run ns h n limit f' s' = some res ∧ s'.ok = true ∧
        s'.count = s.count ∧ s'.first = s.first ∧ s'.last = s.last ∧
        s.steps.toNat ≤ s'.steps.toNat ∧ Left ns h s.cur s' := by
  obtain ⟨f, rfl, hrun'⟩ := run_step hok hcur hrun
  clear hrun
  have hrun := hrun'
  clear hrun'
  have hvok := run_ok hrun hres
  rcases s with ⟨ok, steps, cur, state, count, first, last⟩
  simp only at hok hst hcur
  subst hok hst
  have h20 : ¬ (2 : UInt32) = 0 := by decide
  have h21 : ¬ (2 : UInt32) = 1 := by decide
  by_cases hlim : steps ≥ limit
  · simp [vstep, hlim] at hvok
  obtain ⟨hs1, _⟩ := steps_succ hlim
  by_cases k1 : (rd ns cur).count =
      (rd ns cur).weight + (rd ns (rd ns cur).left).count + (rd ns (rd ns cur).right).count
  case neg =>
    by_cases c1 : (rd ns cur).parent = h <;> by_cases c2 : (rd ns cur).parent ≥ n <;>
      simp [vstep, hlim, h20, h21, k1, c1, c2] at hvok
  by_cases c1 : (rd ns cur).parent = h
  · have e : vstep ns h n limit ⟨true, steps, cur, 2, count, first, last⟩ =
        ⟨true, steps + 1, h, 2, count, first, last⟩ := by simp [vstep, hlim, k1, c1]
    rw [e] at hrun
    exact ⟨k1, f, _, Nat.lt_succ_self f, hrun, rfl, rfl, rfl, rfl, by simp only [hs1]; omega,
      fun _ => rfl, fun hne => absurd c1 hne⟩
  by_cases c2 : (rd ns cur).parent ≥ n
  · simp [vstep, hlim, h20, h21, c1, c2] at hvok
  have hup : (rd ns cur).parent.toNat < ns.size := by
    rw [← hn]
    exact UInt32.lt_iff_toNat_lt.mp (UInt32.not_le.mp c2)
  have e : vstep ns h n limit ⟨true, steps, cur, 2, count, first, last⟩ =
      ⟨true, steps + 1, (rd ns cur).parent,
        if (rd ns (rd ns cur).parent).left = cur then 1 else 2, count, first, last⟩ := by
    simp [vstep, hlim, k1, c1, c2]
  rw [e] at hrun
  exact ⟨k1, f, _, Nat.lt_succ_self f, hrun, rfl, rfl, rfl, rfl, by simp only [hs1]; omega,
    fun hp => absurd hp c1, fun _ => ⟨hup, rfl, rfl⟩⟩

/-- The two halves of the walk of one subtree: from the arrival at a hook
(`state = 0`) and from the return out of its left subtree (`state = 1`),
an accepting run has walked a subtree whose links, parent links, count
equations and keys it checked, and has climbed out of it. -/
theorem walk_sound {ns : Array TreeNode} {h n : UInt32} {limit : UInt64} (hn : n.toNat = ns.size) :
    ∀ (fuel : Nat),
      (∀ (s : St) (vis : List UInt32) (res : St), s.ok = true → s.state = 0 → s.cur ≠ h →
        s.cur.toNat < ns.size → Seen ns h vis s → run ns h n limit fuel s = some res →
        res.ok = true →
        ∃ t f' s', f' < fuel ∧ run ns h n limit f' s' = some res ∧ s'.ok = true ∧
          Shape ns h t (rd ns s.cur).parent s.cur ∧ t ≠ .nil ∧ CountedWrap ns t ∧ Split ns h t ∧
          Seen ns h (vis ++ t.inorder) s' ∧ Left ns h s.cur s') ∧
      (∀ (s : St) (vis : List UInt32) (l : T) (res : St), s.ok = true → s.state = 1 → s.cur ≠ h →
        s.cur.toNat < ns.size → Shape ns h l s.cur (rd ns s.cur).left → CountedWrap ns l →
        Split ns h l → Seen ns h (vis ++ l.inorder) s → run ns h n limit fuel s = some res →
        res.ok = true →
        ∃ r f' s', f' < fuel ∧ run ns h n limit f' s' = some res ∧ s'.ok = true ∧
          Shape ns h (.node l s.cur r) (rd ns s.cur).parent s.cur ∧
          CountedWrap ns (.node l s.cur r) ∧ Split ns h (.node l s.cur r) ∧
          Seen ns h (vis ++ (T.node l s.cur r).inorder) s' ∧ Left ns h s.cur s') := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | _ fuel ih =>
  have h10 : ¬ (1 : UInt32) = 0 := by decide
  constructor
  · intro s vis res hok hst hcur hsz hseen hrun hres
    obtain ⟨f, rfl, hrun'⟩ := run_step hok hcur hrun
    clear hrun
    have hrun := hrun'
    clear hrun'
    have hvok := run_ok hrun hres
    rcases s with ⟨ok, steps, cur, state, count, first, last⟩
    simp only at hok hst hcur hsz
    subst hok hst
    by_cases hlim : steps ≥ limit
    · simp [vstep, hlim] at hvok
    obtain ⟨hs1, _⟩ := steps_succ hlim
    by_cases c1 : (rd ns cur).left = h
    · have e : vstep ns h n limit ⟨true, steps, cur, 0, count, first, last⟩ =
          ⟨true, steps + 1, cur, 1, count, first, last⟩ := by simp [vstep, hlim, c1]
      rw [e] at hrun
      obtain ⟨r, f', s', hf', hrun', hok', hshape, hcw, hsplit, hseen', hleft⟩ :=
        (ih f (Nat.lt_succ_self f)).2 ⟨true, steps + 1, cur, 1, count, first, last⟩ vis .nil res
          rfl rfl hcur hsz c1 trivial trivial
          (by
            have := hseen.congr (s' := ⟨true, steps + 1, cur, 1, count, first, last⟩) rfl rfl rfl
              (by simp only [hs1]; omega)
            simpa [T.inorder] using this) hrun hres
      exact ⟨.node .nil cur r, f', s', by omega, hrun', hok', hshape, by simp, hcw, hsplit,
        hseen', hleft⟩
    by_cases c2 : (rd ns cur).left ≥ n
    · simp [vstep, hlim, c1, c2] at hvok
    by_cases c3 : (rd ns (rd ns cur).left).parent = cur
    case neg => simp [vstep, hlim, c1, c2, c3] at hvok
    have hcsz : (rd ns cur).left.toNat < ns.size := by
      rw [← hn]
      exact UInt32.lt_iff_toNat_lt.mp (UInt32.not_le.mp c2)
    have e : vstep ns h n limit ⟨true, steps, cur, 0, count, first, last⟩ =
        ⟨true, steps + 1, (rd ns cur).left, 0, count, first, last⟩ := by
      simp [vstep, hlim, c1, c2, c3]
    rw [e] at hrun
    obtain ⟨l, f1, s1, hf1, hrun1, hok1, hshl, _, hcwl, hspl, hseen1, hleft1⟩ :=
      (ih f (Nat.lt_succ_self f)).1 ⟨true, steps + 1, (rd ns cur).left, 0, count, first, last⟩
        vis res rfl rfl c1 hcsz
        (hseen.congr (s' := ⟨true, steps + 1, (rd ns cur).left, 0, count, first, last⟩) rfl rfl rfl
          (by simp only [hs1]; omega)) hrun hres
    simp only [c3] at hshl
    obtain ⟨_, hc1, hst1⟩ := hleft1.2 (by simp only [c3]; exact hcur)
    simp only [c3, ↓reduceIte] at hc1 hst1
    obtain ⟨r, f', s', hf', hrun', hok', hshape, hcw, hsplit, hseen', hleft⟩ :=
      (ih f1 (by omega)).2 s1 vis l res hok1 hst1 (by rw [hc1]; exact hcur) (by rw [hc1]; exact hsz)
        (by rw [hc1]; exact hshl) hcwl hspl hseen1 hrun1 hres
    rw [hc1] at hshape hcw hsplit hseen' hleft
    exact ⟨.node l cur r, f', s', by omega, hrun', hok', hshape, by simp, hcw, hsplit, hseen',
      hleft⟩
  · intro s vis l res hok hst hcur hsz hsl hcwl hspl hseen hrun hres
    obtain ⟨f, rfl, hrun'⟩ := run_step hok hcur hrun
    clear hrun
    have hrun := hrun'
    clear hrun'
    have hvok := run_ok hrun hres
    rcases s with ⟨ok, steps, cur, state, count, first, last⟩
    simp only at hok hst hcur hsz hsl
    subst hok hst
    by_cases hlim : steps ≥ limit
    · simp [vstep, hlim] at hvok
    obtain ⟨hs1, hs2⟩ := steps_succ hlim
    by_cases kk : count > 0 ∧ (rd ns cur).key < last
    · by_cases c1 : (rd ns cur).right = h <;> by_cases c2 : (rd ns cur).right ≥ n <;>
        by_cases c3 : (rd ns (rd ns cur).right).parent = cur <;>
        simp [vstep, hlim, h10, kk, c1, c2, c3] at hvok
    have hvis : ∀ s' : St, s'.count = count + 1 → s'.first = (if count = 0 then cur else first) →
        s'.last = (rd ns cur).key → s'.steps.toNat = steps.toNat + 1 →
        Seen ns h (vis ++ l.inorder ++ [cur]) s' := fun s' e1 e2 e3 e4 =>
      hseen.visit kk e1 e2 e3 e4 hs2
    by_cases c1 : (rd ns cur).right = h
    · have e : vstep ns h n limit ⟨true, steps, cur, 1, count, first, last⟩ =
          ⟨true, steps + 1, cur, 2, count + 1, if count = 0 then cur else first,
            (rd ns cur).key⟩ := by simp [vstep, hlim, h10, kk, c1]
      rw [e] at hrun
      obtain ⟨hceq, f', s', hf', hrun', hok', e1, e2, e3, e4, hleft⟩ :=
        fin_step hn (s := ⟨true, steps + 1, cur, 2, count + 1, if count = 0 then cur else first,
          (rd ns cur).key⟩) rfl rfl hcur hrun hres
      refine ⟨.nil, f', s', by omega, hrun', hok', ⟨rfl, hcur, hsz, rfl, hsl, c1⟩,
        ⟨hceq, hcwl, trivial⟩, ⟨fun hr => absurd c1 hr, hspl, trivial⟩, ?_, hleft⟩
      have := (hvis ⟨true, steps + 1, cur, 2, count + 1, if count = 0 then cur else first,
        (rd ns cur).key⟩ rfl rfl rfl hs1).congr e1 e2 e3 e4
      simpa [T.inorder] using this
    by_cases c2 : (rd ns cur).right ≥ n
    · simp [vstep, hlim, h10, c1, c2] at hvok
    by_cases c3 : (rd ns (rd ns cur).right).parent = cur
    case neg => simp [vstep, hlim, h10, c1, c2, c3] at hvok
    have hcsz : (rd ns cur).right.toNat < ns.size := by
      rw [← hn]
      exact UInt32.lt_iff_toNat_lt.mp (UInt32.not_le.mp c2)
    have e : vstep ns h n limit ⟨true, steps, cur, 1, count, first, last⟩ =
        ⟨true, steps + 1, (rd ns cur).right, 0, count + 1, if count = 0 then cur else first,
          (rd ns cur).key⟩ := by simp [vstep, hlim, h10, kk, c1, c2, c3]
    rw [e] at hrun
    obtain ⟨r, f1, s1, hf1, hrun1, hok1, hshr, _, hcwr, hspr, hseen1, hleft1⟩ :=
      (ih f (Nat.lt_succ_self f)).1 ⟨true, steps + 1, (rd ns cur).right, 0, count + 1,
          if count = 0 then cur else first, (rd ns cur).key⟩ (vis ++ l.inorder ++ [cur]) res rfl rfl
        c1 hcsz (hvis _ rfl rfl rfl hs1) hrun hres
    simp only [c3] at hshr
    obtain ⟨_, hc1, hst1⟩ := hleft1.2 (by simp only [c3]; exact hcur)
    simp only [c3] at hc1 hst1
    by_cases hw : (rd ns cur).left = (rd ns cur).right
    · -- The right link repeats the left link: the walk is back where it
      -- was with less fuel, and can never leave this hook.
      exfalso
      rw [if_pos hw] at hst1
      obtain ⟨r', _, _, _, _, _, _, _, hsplit', _, _⟩ :=
        (ih f1 (by omega)).2 s1 _ r res hok1 hst1 (by rw [hc1]; exact hcur)
          (by rw [hc1]; exact hsz) (by rw [hc1, hw]; exact hshr) hcwr hspr hseen1 hrun1 hres
      rw [hc1] at hsplit'
      exact hsplit'.1 c1 hw
    · rw [if_neg hw] at hst1
      obtain ⟨hceq, f', s', hf', hrun', hok', e1, e2, e3, e4, hleft⟩ :=
        fin_step hn hok1 hst1 (by rw [hc1]; exact hcur) hrun1 hres
      rw [hc1] at hceq hleft
      refine ⟨r, f', s', by omega, hrun', hok', ⟨rfl, hcur, hsz, rfl, hsl, hshr⟩,
        ⟨hceq, hcwl, hcwr⟩, ⟨fun _ => hw, hspl, hspr⟩, ?_, hleft⟩
      have := hseen1.congr e1 e2 e3 e4
      simpa [T.inorder] using this

/-! ## `tree_validate` -/

/-- Everything `tree_validate` checks: the links spell a tree `t`, keys
are non-decreasing in order, the cached leftmost element and the cached
size are exact, the count equation holds at every hook modulo `2 ^ 32`,
and the header's balance word and count are 0. -/
structure Valid (ns : Array TreeNode) (h : UInt32) (t : T) : Prop where
  tree : Tree ns h t
  sorted : Sorted ns t
  first : FirstCached ns h t
  counted : CountedWrap ns t
  size : (rd ns h).key.toNat = t.inorder.length
  black : (rd ns h).meta_ = 0
  count : (rd ns h).count = 0

theorem size_toNat {ns : Array TreeNode} (hsz : ns.size < 4294967296) :
    ns.size.toUInt32.toNat = ns.size := by
  rw [Nat.toUInt32, UInt32.toNat_ofNat']
  exact Nat.mod_eq_of_lt hsz

/-- The value of `ok` before the loop: the root link is the header, or an
in-range hook whose parent link is the header. -/
def ok0 (ns : Array TreeNode) (h : UInt32) : Bool :=
  if (rd ns h).left = h then true
  else if (rd ns h).left ≥ ns.size.toUInt32 then false
  else (rd ns (rd ns h).left).parent == h

/-- The result of `tree_validate` from the final loop state. -/
def verdict (ns : Array TreeNode) (h : UInt32) (res : St) : Bool :=
  res.ok && res.count == (rd ns h).key && (rd ns h).right == res.first &&
    (rd ns h).meta_ == 0 && (rd ns h).count == 0

/-- The step limit of the walk. -/
def limitOf (ns : Array TreeNode) : UInt64 := ns.size.toUInt32.toUInt64 * 3 + 3

theorem map_tup_bind {β : Type} (o : Option St)
    (f : Bool × UInt64 × UInt32 × UInt32 × UInt64 × UInt32 × UInt64 → Option β) (g : St → β)
    (hfg : ∀ s, f s.tup = some (g s)) : (o.map St.tup).bind f = o.map g := by
  cases o with
  | none => rfl
  | some s => simpa using hfg s

theorem validate_eq (ns : Array TreeNode) (h : UInt32) (fuel : Nat) :
    tree_validate ns h fuel =
      if h ≥ ns.size.toUInt32 then some (false, ns)
      else (run ns h ns.size.toUInt32 (limitOf ns) fuel
        ⟨ok0 ns h, 0, (rd ns h).left, 0, 0, h, 0⟩).map (fun res => (verdict ns h res, ns)) := by
  unfold tree_validate
  simp only [getD_rd, loop_eq']
  by_cases hh : h ≥ ns.size.toUInt32
  · simp [hh]
  by_cases hr : (rd ns h).left = h
  · simp [hh, hr, ok0, verdict, limitOf]
    rw [Option.bind_assoc]
    refine map_tup_bind _ _ _ ?_
    intro s
    simp [St.tup]
  by_cases c2 : (rd ns h).left ≥ ns.size.toUInt32
  · have c2' : ¬ (rd ns h).left < UInt32.ofNat ns.size := UInt32.not_lt.mpr c2
    have hne : ((rd ns h).left == h) = false := by simpa using hr
    simp [hh, hr, hne, c2, c2', ok0, verdict, limitOf]
    rw [Option.bind_assoc]
    refine map_tup_bind _ _ _ ?_
    intro s
    simp [St.tup]
  have c2' : (rd ns h).left < UInt32.ofNat ns.size := UInt32.not_le.mp c2
  simp [hh, hr, c2, c2', ok0, verdict, limitOf]
  rw [Option.bind_assoc]
  refine map_tup_bind _ _ _ ?_
  intro s
  simp [St.tup]

theorem run_false {ns : Array TreeNode} {h n : UInt32} {limit : UInt64} {fuel : Nat} {s res : St}
    (hok : s.ok = false) (hrun : run ns h n limit fuel s = some res) : res.ok = false := by
  cases hr : res.ok with
  | false => rfl
  | true => rw [run_ok hrun hr] at hok; exact absurd hok (by simp)

/-- Soundness: when `tree_validate` returns true, the hook array spells a
tree for which everything it checks holds. The size hypothesis is the
bound of a span length. -/
theorem tree_validate_sound {ns ns' : Array TreeNode} {h : UInt32} {fuel : Nat}
    (hsz : ns.size < 4294967296) (hv : tree_validate ns h fuel = some (true, ns')) :
    ∃ t, Valid ns h t := by
  have hn := size_toNat hsz
  rw [validate_eq] at hv
  by_cases hh : h ≥ ns.size.toUInt32
  · simp [hh] at hv
  have hhsz : h.toNat < ns.size := by
    rw [← hn]
    exact UInt32.lt_iff_toNat_lt.mp (UInt32.not_le.mp hh)
  rw [if_neg hh] at hv
  cases hrun : run ns h ns.size.toUInt32 (limitOf ns) fuel ⟨ok0 ns h, 0, (rd ns h).left, 0, 0, h, 0⟩ with
  | none => simp [hrun] at hv
  | some res =>
    simp only [hrun, Option.map_some, Option.some.injEq, Prod.mk.injEq, verdict, Bool.and_eq_true,
      beq_iff_eq] at hv
    obtain ⟨⟨⟨⟨⟨hres, hcnt⟩, hfirst⟩, hmeta⟩, hcount⟩, _⟩ := hv
    have hok := run_ok hrun hres
    simp only at hok
    by_cases hr : (rd ns h).left = h
    · have := run_stop (s := ⟨ok0 ns h, 0, (rd ns h).left, 0, 0, h, 0⟩) hr hrun
      subst this
      simp only at hcnt hfirst
      refine ⟨.nil, ⟨hsz, hhsz, hr, List.nodup_nil⟩, List.Pairwise.nil, ?_, trivial, ?_, hmeta, hcount⟩
      · simp [FirstCached, T.inorder, hfirst]
      · rw [← hcnt]; rfl
    by_cases c2 : (rd ns h).left ≥ ns.size.toUInt32
    · simp [ok0, hr, c2] at hok
    have hpar : (rd ns (rd ns h).left).parent = h := by simpa [ok0, hr, c2] using hok
    have hrsz : (rd ns h).left.toNat < ns.size := by
      rw [← hn]
      exact UInt32.lt_iff_toNat_lt.mp (UInt32.not_le.mp c2)
    rw [hok] at hrun
    obtain ⟨t, f', s', _, hrun', _, hshape, _, hcw, hsplit, hseen, hleft⟩ :=
      (walk_sound hn fuel).1 ⟨true, 0, (rd ns h).left, 0, 0, h, 0⟩ [] res rfl rfl hr hrsz
        ⟨rfl, rfl, List.Pairwise.nil, by simp, by simp, Nat.le_refl _⟩ hrun hres
    simp only [hpar] at hshape
    have := run_stop (hleft.1 hpar) hrun'
    subst this
    simp only [List.nil_append] at hseen
    refine ⟨t, ⟨hsz, hhsz, hshape, nodup_of_split hshape Up.top hsplit⟩, hseen.sorted, ?_, hcw, ?_,
      hmeta, hcount⟩
    · rw [FirstCached, hfirst]; exact hseen.first
    · rw [← hcnt]; exact hseen.count

/-! ## Completeness: the walk accepts a valid tree -/

theorem split_of_nodup {ns : Array TreeNode} {h : UInt32} : ∀ {t : T} {p x : UInt32},
    Shape ns h t p x → t.inorder.Nodup → Split ns h t := by
  intro t
  induction t with
  | nil => intro p x _ _; trivial
  | node l i r ihl ihr =>
    intro p x hs hnd
    simp only [Shape] at hs
    obtain ⟨_, _, _, _, hl, hr⟩ := hs
    simp only [T.inorder] at hnd
    refine ⟨?_, ihl hl (hnd.sublist (by simp)), ihr hr (hnd.sublist (by simp))⟩
    intro hrh he
    rcases shape_root_mem hr with e | e
    · exact hrh e
    · rcases shape_root_mem hl with e2 | e2
      · exact hrh (he ▸ e2)
      · rw [he] at e2
        grind

theorem run_succ {ns : Array TreeNode} {h n : UInt32} {limit : UInt64} {fuel : Nat} {s : St}
    (hok : s.ok = true) (hcur : s.cur ≠ h) :
    run ns h n limit (fuel + 1) s = run ns h n limit fuel (vstep ns h n limit s) := by
  simp [run, hok, hcur]

theorem Seen.pass {ns : Array TreeNode} {h : UInt32} {vis : List UInt32} {s : St} {x : UInt32}
    (hs : Seen ns h vis s)
    (hp : (vis ++ [x]).Pairwise (fun a b => (rd ns a).key ≤ (rd ns b).key)) :
    ¬ (s.count > 0 ∧ (rd ns x).key < s.last) := by
  rintro ⟨hpos, hlt⟩
  have hne : vis ≠ [] := by
    intro e
    rw [count_pos_iff, hs.count, e] at hpos
    simp at hpos
  obtain ⟨j, hj, e⟩ := hs.mem hne
  rw [List.pairwise_append] at hp
  have := hp.2.2 j hj x (by simp)
  rw [← e] at this
  exact UInt64.not_lt.mpr this hlt

theorem not_ge_of_lt {a b : UInt64} (hlt : a.toNat < b.toNat) : ¬ a ≥ b :=
  UInt64.not_le.mpr (UInt64.lt_iff_toNat_lt.mpr hlt)

theorem not_ge_of_lt32 {a b : UInt32} (hlt : a.toNat < b.toNat) : ¬ a ≥ b :=
  UInt32.not_le.mpr (UInt32.lt_iff_toNat_lt.mpr hlt)

/-- On a well-formed subtree whose count equations hold and whose keys
continue the visited ones in order, the walk takes three steps per hook
and climbs out with `ok` still true. -/
theorem walk_complete {ns : Array TreeNode} {h n : UInt32} {limit : UInt64} (hn : n.toNat = ns.size) :
    ∀ (t : T) (p x : UInt32) (vis : List UInt32) (s : St) (fuel : Nat),
      Shape ns h t p x → t ≠ .nil → (p ≠ h → p.toNat < ns.size) → CountedWrap ns t →
      Split ns h t → s.ok = true → s.state = 0 → s.cur = x → Seen ns h vis s →
      (vis ++ t.inorder).Pairwise (fun a b => (rd ns a).key ≤ (rd ns b).key) →
      s.steps.toNat + 3 * t.inorder.length ≤ limit.toNat →
      ∃ s', run ns h n limit (fuel + 3 * t.inorder.length) s = run ns h n limit fuel s' ∧
        s'.ok = true ∧ Seen ns h (vis ++ t.inorder) s' ∧
        s'.steps.toNat = s.steps.toNat + 3 * t.inorder.length ∧ (p = h → s'.cur = h) ∧
        (p ≠ h → s'.cur = p ∧ s'.state = if (rd ns p).left = x then 1 else 2) := by
  intro t
  induction t with
  | nil => intro p x vis s fuel _ hne; exact absurd rfl hne
  | node l i r ihl ihr =>
    intro p x vis s fuel hs _ hpsz hcw hsp hok hst hcur hseen hpw hlim
    simp only [Shape] at hs
    obtain ⟨rfl, hih, hisz, hp, hl, hr⟩ := hs
    obtain ⟨hceq, hcwl, hcwr⟩ := hcw
    obtain ⟨hlr, hspl, hspr⟩ := hsp
    rcases s with ⟨ok, steps, cur, state, count, first, last⟩
    simp only at hok hst hcur hlim
    subst hok hst hcur
    simp only [T.inorder, List.length_append, List.length_cons] at hlim ⊢
    have h10 : ¬ (1 : UInt32) = 0 := by decide
    have h20 : ¬ (2 : UInt32) = 0 := by decide
    have h21 : ¬ (2 : UInt32) = 1 := by decide
    have hpl : (vis ++ l.inorder).Pairwise (fun a b => (rd ns a).key ≤ (rd ns b).key) :=
      hpw.sublist (by simp [T.inorder])
    have hpx : ((vis ++ l.inorder) ++ [cur]).Pairwise (fun a b => (rd ns a).key ≤ (rd ns b).key) :=
      hpw.sublist (by simp [T.inorder])
    have hpr : ((vis ++ l.inorder ++ [cur]) ++ r.inorder).Pairwise
        (fun a b => (rd ns a).key ≤ (rd ns b).key) := by
      simpa [T.inorder] using hpw
    -- Arrive at `cur` and walk the left subtree.
    have hA : ∀ F, ∃ sA, run ns h n limit (F + 1 + 3 * l.inorder.length)
          ⟨true, steps, cur, 0, count, first, last⟩ = run ns h n limit F sA ∧
        sA.ok = true ∧ sA.cur = cur ∧ sA.state = 1 ∧ Seen ns h (vis ++ l.inorder) sA ∧
        sA.steps.toNat = steps.toNat + 1 + 3 * l.inorder.length := by
      intro F
      have hl0 : ¬ steps ≥ limit := not_ge_of_lt (by omega)
      obtain ⟨hs1, _⟩ := steps_succ hl0
      cases l with
      | nil =>
        simp only [Shape] at hl
        refine ⟨⟨true, steps + 1, cur, 1, count, first, last⟩, ?_, rfl, rfl, rfl, ?_, ?_⟩
        · simp only [T.inorder, List.length_nil, Nat.mul_zero, Nat.add_zero]
          rw [run_succ rfl hih]
          simp [vstep, hl0, hl]
        · simpa [T.inorder] using hseen.congr (s' := ⟨true, steps + 1, cur, 1, count, first, last⟩)
            rfl rfl rfl (by simp only [hs1]; omega)
        · simp only [hs1, T.inorder, List.length_nil]
      | node ll li lr =>
        have hl' := hl
        simp only [Shape] at hl'
        obtain ⟨hli, hlih, hlisz, hlip, _, _⟩ := hl'
        have c1 : ¬ (rd ns cur).left = h := by rw [hli]; exact hlih
        have c2 : ¬ (rd ns cur).left ≥ n := not_ge_of_lt32 (by rw [hn, hli]; exact hlisz)
        have c3 : (rd ns (rd ns cur).left).parent = cur := by rw [hli]; exact hlip
        obtain ⟨sA, hrunA, hokA, hseenA, hstA, _, hupA⟩ :=
          ihl cur (rd ns cur).left vis ⟨true, steps + 1, (rd ns cur).left, 0, count, first, last⟩ F hl
            (by simp) (fun _ => hisz) hcwl hspl rfl rfl rfl
            (hseen.congr (s' := ⟨true, steps + 1, (rd ns cur).left, 0, count, first, last⟩) rfl rfl
              rfl (by simp only [hs1]; omega)) hpl
            (by simp only [hs1]; simp only [T.inorder, List.length_append, List.length_cons] at hlim ⊢; omega)
        obtain ⟨hcA, hstateA⟩ := hupA hih
        refine ⟨sA, ?_, hokA, hcA, by simpa using hstateA, hseenA, ?_⟩
        · have hfu : F + 1 + 3 * (T.node ll li lr).inorder.length =
              F + 3 * (T.node ll li lr).inorder.length + 1 := by omega
          rw [← hrunA, hfu, run_succ rfl hih]
          simp [vstep, hl0, c1, c2, c3]
        · rw [hstA]; simp only [hs1]
    -- Visit `cur` and walk the right subtree.
    have hB : ∀ F (sA : St), sA.ok = true → sA.cur = cur → sA.state = 1 →
        Seen ns h (vis ++ l.inorder) sA →
        sA.steps.toNat = steps.toNat + 1 + 3 * l.inorder.length →
        ∃ sB, run ns h n limit (F + 1 + 3 * r.inorder.length) sA = run ns h n limit F sB ∧
          sB.ok = true ∧ sB.cur = cur ∧ sB.state = 2 ∧
          Seen ns h (vis ++ l.inorder ++ [cur] ++ r.inorder) sB ∧
          sB.steps.toNat = sA.steps.toNat + 1 + 3 * r.inorder.length := by
      intro F sA hokA hcA hstA hseenA hstepsA
      rcases sA with ⟨okA, stepsA, curA, stateA, countA, firstA, lastA⟩
      simp only at hokA hcA hstA hstepsA
      subst hokA hcA hstA
      have hl0 : ¬ stepsA ≥ limit := not_ge_of_lt (by omega)
      obtain ⟨hs1, hs2⟩ := steps_succ hl0
      have kk := hseenA.pass hpx
      have hvis : ∀ s' : St, s'.count = countA + 1 →
          s'.first = (if countA = 0 then curA else firstA) →
          s'.last = (rd ns curA).key → s'.steps.toNat = stepsA.toNat + 1 →
          Seen ns h (vis ++ l.inorder ++ [curA]) s' := fun s' e1 e2 e3 e4 =>
        hseenA.visit kk e1 e2 e3 e4 hs2
      cases r with
      | nil =>
        simp only [Shape] at hr
        refine ⟨⟨true, stepsA + 1, curA, 2, countA + 1, if countA = 0 then curA else firstA,
          (rd ns curA).key⟩, ?_, rfl, rfl, rfl, ?_, ?_⟩
        · simp only [T.inorder, List.length_nil, Nat.mul_zero, Nat.add_zero]
          rw [run_succ rfl hih]
          simp [vstep, hl0, kk, hr]
        · simpa [T.inorder] using hvis ⟨true, stepsA + 1, curA, 2, countA + 1,
            if countA = 0 then curA else firstA, (rd ns curA).key⟩ rfl rfl rfl hs1
        · simp only [hs1, T.inorder, List.length_nil]
      | node rl ri rr =>
        have hr' := hr
        simp only [Shape] at hr'
        obtain ⟨hri, hrih, hrisz, hrip, _, _⟩ := hr'
        have c1 : ¬ (rd ns curA).right = h := by rw [hri]; exact hrih
        have c2 : ¬ (rd ns curA).right ≥ n := not_ge_of_lt32 (by rw [hn, hri]; exact hrisz)
        have c3 : (rd ns (rd ns curA).right).parent = curA := by rw [hri]; exact hrip
        obtain ⟨sB, hrunB, hokB, hseenB, hstB, _, hupB⟩ :=
          ihr curA (rd ns curA).right (vis ++ l.inorder ++ [curA])
            ⟨true, stepsA + 1, (rd ns curA).right, 0, countA + 1,
              if countA = 0 then curA else firstA, (rd ns curA).key⟩ F hr (by simp)
            (fun _ => hisz) hcwr hspr rfl rfl rfl (hvis _ rfl rfl rfl hs1) hpr
            (by simp only [hs1]; simp only [T.inorder, List.length_append, List.length_cons] at hlim ⊢; omega)
        obtain ⟨hcB, hstateB⟩ := hupB hih
        rw [if_neg (hlr c1)] at hstateB
        refine ⟨sB, ?_, hokB, hcB, hstateB, hseenB, ?_⟩
        · have hfu : F + 1 + 3 * (T.node rl ri rr).inorder.length =
              F + 3 * (T.node rl ri rr).inorder.length + 1 := by omega
          rw [← hrunB, hfu, run_succ rfl hih]
          simp [vstep, hl0, kk, c1, c2, c3]
        · rw [hstB]; simp only [hs1]
    -- Leave `cur`.
    obtain ⟨sA, hrunA, hokA, hcA, hstA, hseenA, hstepsA⟩ :=
      hA (fuel + 1 + (1 + 3 * r.inorder.length))
    obtain ⟨sB, hrunB, hokB, hcB, hstB, hseenB, hstepsB⟩ :=
      hB (fuel + 1) sA hokA hcA hstA hseenA hstepsA
    rcases sB with ⟨okB, stepsB, curB, stateB, countB, firstB, lastB⟩
    simp only at hokB hcB hstB hstepsB
    subst hokB hcB hstB
    have hl0 : ¬ stepsB ≥ limit := not_ge_of_lt (by omega)
    obtain ⟨hs1, _⟩ := steps_succ hl0
    have hfuel : fuel + 3 * (l.inorder.length + (r.inorder.length + 1)) =
        fuel + 1 + (1 + 3 * r.inorder.length) + 1 + 3 * l.inorder.length := by omega
    have hfuel2 : fuel + 1 + (1 + 3 * r.inorder.length) = fuel + 1 + 1 + 3 * r.inorder.length := by
      omega
    rw [hfuel, hrunA, hfuel2, hrunB, run_succ rfl hih]
    have hseenX : ∀ s' : St, s'.count = countB → s'.first = firstB → s'.last = lastB →
        s'.steps.toNat = stepsB.toNat + 1 →
        Seen ns h (vis ++ (l.inorder ++ curB :: r.inorder)) s' := fun s' e1 e2 e3 e4 => by
      have := hseenB.congr (s' := s') e1 e2 e3 (by rw [e4]; exact Nat.le_succ _)
      simpa using this
    by_cases c1 : (rd ns curB).parent = h
    · refine ⟨⟨true, stepsB + 1, h, 2, countB, firstB, lastB⟩, ?_, rfl, hseenX _ rfl rfl rfl hs1, ?_,
        fun _ => rfl, fun hne => absurd (hp ▸ c1) hne⟩
      · simp [vstep, hl0, hceq, c1]
      · simp only [hs1]; omega
    · have c2 : ¬ (rd ns curB).parent ≥ n :=
        not_ge_of_lt32 (by rw [hn, hp]; exact hpsz (by rw [← hp]; exact c1))
      refine ⟨⟨true, stepsB + 1, (rd ns curB).parent,
          if (rd ns (rd ns curB).parent).left = curB then 1 else 2, countB, firstB, lastB⟩, ?_, rfl,
        hseenX _ rfl rfl rfl hs1, ?_, fun e => absurd (hp ▸ e) c1, fun _ => ⟨hp, by rw [← hp]⟩⟩
      · simp [vstep, hl0, hceq, c1, c2]
      · simp only [hs1]; omega

theorem limit_toNat {ns : Array TreeNode} (hsz : ns.size < 4294967296) :
    (limitOf ns).toNat = 3 * ns.size + 3 := by
  have h3 : (3 : UInt64).toNat = 3 := rfl
  rw [limitOf, UInt64.toNat_add, UInt64.toNat_mul, UInt32.toNat_toUInt64, size_toNat hsz, h3]
  omega

/-- Completeness: `tree_validate` returns true on every valid tree. Fuel:
more than three steps per element. -/
theorem tree_validate_complete {ns : Array TreeNode} {h : UInt32} {t : T} (hv : Valid ns h t)
    (fuel : Nat) (hfuel : 3 * t.inorder.length + 1 < fuel) :
    tree_validate ns h fuel = some (true, ns) := by
  have hsz := hv.tree.size
  have hn := size_toNat hsz
  have hh : ¬ h ≥ ns.size.toUInt32 := not_ge_of_lt32 (by rw [hn]; exact hv.tree.header)
  rw [validate_eq, if_neg hh]
  have hsh := hv.tree.shape
  have hkey : ∀ c : UInt64, c.toNat = t.inorder.length → (c == (rd ns h).key) = true := by
    intro c hc
    rw [beq_iff_eq]
    exact UInt64.toNat_inj.mp (by rw [hc, hv.size])
  cases t with
  | nil =>
    simp only [Shape] at hsh
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hfc := hv.first
    simp only [FirstCached, T.inorder, List.head?_nil, Option.getD_none] at hfc
    simp [run, ok0, hsh, verdict, hkey 0 rfl, hfc, hv.black, hv.count]
  | node l i r =>
    have hsh' := hsh
    simp only [Shape] at hsh'
    obtain ⟨hri, hih, hisz, hip, _, _⟩ := hsh'
    have c1 : ¬ (rd ns h).left = h := by rw [hri]; exact hih
    have c2 : ¬ (rd ns h).left ≥ ns.size.toUInt32 := not_ge_of_lt32 (by rw [hn, hri]; exact hisz)
    have c3 : (rd ns (rd ns h).left).parent = h := by rw [hri]; exact hip
    have hok : ok0 ns h = true := by simp [ok0, c1, c2, c3]
    have hlen := Tree.length_lt hv.tree
    obtain ⟨f, hf⟩ : ∃ f, fuel = f + 1 + 3 * (T.node l i r).inorder.length :=
      ⟨fuel - 1 - 3 * (T.node l i r).inorder.length, by omega⟩
    obtain ⟨s', hrun, hok', hseen, _, hup, _⟩ :=
      walk_complete (limit := limitOf ns) hn (.node l i r) h (rd ns h).left []
        ⟨true, 0, (rd ns h).left, 0, 0, h, 0⟩ (f + 1) hsh (by simp) (fun hne => absurd rfl hne)
        hv.counted (split_of_nodup hsh hv.tree.nodup) rfl rfl rfl
        ⟨rfl, rfl, List.Pairwise.nil, by simp, by simp, Nat.le_refl _⟩
        (by rw [List.nil_append]; exact hv.sorted)
        (by
          rw [limit_toNat hsz]
          have h0 : (0 : UInt64).toNat = 0 := rfl
          simp only [h0]
          omega)
    have hcur := hup rfl
    rw [hok, hf, hrun]
    simp only [List.nil_append] at hseen
    have hfc := hv.first
    rw [FirstCached, ← hseen.first] at hfc
    simp [run, hcur, verdict, hok', hkey _ hseen.count, hfc, hv.black, hv.count]

theorem vstep_steps {ns : Array TreeNode} {h n : UInt32} {limit : UInt64} {s : St}
    (hlim : ¬ s.steps ≥ limit) : (vstep ns h n limit s).steps = s.steps + 1 := by
  simp only [vstep, if_neg hlim]
  repeat' split
  all_goals rfl

/-- The walk ends: every iteration takes a step towards the limit. -/
theorem run_total {ns : Array TreeNode} {h n : UInt32} {limit : UInt64} : ∀ (fuel : Nat) (s : St),
    s.steps.toNat ≤ limit.toNat → limit.toNat - s.steps.toNat + 2 ≤ fuel →
    ∃ res, run ns h n limit fuel s = some res := by
  intro fuel
  induction fuel with
  | zero => intro s _ hf; omega
  | succ fuel ih =>
    intro s hle hf
    by_cases hc : s.ok = true ∧ s.cur ≠ h
    case neg => exact ⟨s, by simp [run, hc]⟩
    rw [run_succ hc.1 hc.2]
    by_cases hlim : s.steps ≥ limit
    · obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      have hvf : (vstep ns h n limit s).ok = false := by simp [vstep, hlim]
      exact ⟨vstep ns h n limit s, by simp [run, hvf]⟩
    · obtain ⟨hs1, _⟩ := steps_succ hlim
      have hlt : s.steps.toNat < limit.toNat := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp hlim)
      exact ih (vstep ns h n limit s) (by rw [vstep_steps hlim, hs1]; omega)
        (by rw [vstep_steps hlim, hs1]; omega)

/-- `tree_validate` decides `Valid`: with fuel for the step limit it
returns, leaves the hook array unchanged, and returns true exactly when
the hook array spells a valid tree. The size hypothesis is the bound of a
span length. -/
theorem tree_validate_decides {ns : Array TreeNode} {h : UInt32} (hsz : ns.size < 4294967296)
    (fuel : Nat) (hfuel : 3 * ns.size + 5 ≤ fuel) :
    ∃ b, tree_validate ns h fuel = some (b, ns) ∧ (b = true ↔ ∃ t, Valid ns h t) := by
  have htot : ∃ b, tree_validate ns h fuel = some (b, ns) := by
    rw [validate_eq]
    by_cases hh : h ≥ ns.size.toUInt32
    · exact ⟨false, by simp [hh]⟩
    · obtain ⟨res, hres⟩ := run_total (ns := ns) (h := h) (n := ns.size.toUInt32)
        (limit := limitOf ns) fuel ⟨ok0 ns h, 0, (rd ns h).left, 0, 0, h, 0⟩ (Nat.zero_le _)
        (by
          rw [limit_toNat hsz]
          have h0 : (0 : UInt64).toNat = 0 := rfl
          simp only [h0]
          omega)
      exact ⟨verdict ns h res, by simp [hh, hres]⟩
  obtain ⟨b, hb⟩ := htot
  refine ⟨b, hb, ?_, ?_⟩
  · intro e
    subst e
    exact tree_validate_sound hsz hb
  · rintro ⟨t, hv⟩
    have hlen := Tree.length_lt hv.tree
    have := tree_validate_complete hv fuel (by omega)
    rw [hb] at this
    simpa using this

/-! ## `rb_validate`: the coloring checks -/

/-- The number of black hooks in a list. -/
def nb (ns : Array TreeNode) : List UInt32 → Nat
  | [] => 0
  | j :: l => nb ns l + (if (rd ns j).meta_ = 0 then 1 else 0)

theorem nb_le (ns : Array TreeNode) : ∀ (l : List UInt32), nb ns l ≤ l.length := by
  intro l
  induction l with
  | nil => simp [nb]
  | cons j l ih =>
    simp only [nb, List.length_cons]
    split <;> omega

/-- The inner loop of `rb_validate` counts the black hooks from `x` up to
the root. Fuel: more than the depth of `x`. -/
theorem blacks_loop (ns : Array TreeNode) (h : UInt32) : ∀ (c : List Frame) (p x : UInt32) (m fuel : Nat),
    Path ns h c p x h (rd ns h).left → x ≠ h → (rd ns x).parent = p → c.length + 1 < fuel →
    rb_validate.loop2 ns h (UInt32.ofNat m) x fuel =
      some (UInt32.ofNat (m + nb ns (x :: spine c)), h) := by
  intro c
  induction c with
  | nil =>
    intro p x m fuel hp hx hpar hf
    simp only [Path] at hp
    rw [hp.1] at hpar
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 2 := ⟨fuel - 2, by simp at hf; omega⟩
    have hne : (x != h) = true := by simpa using hx
    have h1 : UInt32.ofNat m + 1 = UInt32.ofNat (m + 1) := (UInt32.ofNat_add m 1).symm
    have hstop : ∀ b : UInt32, rb_validate.loop2 ns h b h (f + 1) = some (b, h) := by
      intro b
      simp [rb_validate.loop2]
    unfold rb_validate.loop2
    simp only [hne, ↓reduceIte, getD_rd, hpar]
    by_cases hm : (rd ns x).meta_ = 0
    · simp only [hm, beq_self_eq_true, ↓reduceIte, pure_bind, h1, hstop, nb, spine, List.map_nil,
        Nat.zero_add]
    · have hb : ((rd ns x).meta_ == 0) = false := by simpa using hm
      simp only [hb, Bool.false_eq_true, ↓reduceIte, pure_bind, hstop, nb, spine, List.map_nil, hm,
        Nat.add_zero]
  | cons f c ih =>
    intro p x m fuel hp hx hpar hf
    obtain ⟨fu, rfl⟩ : ∃ fu, fuel = fu + 1 := ⟨fuel - 1, by omega⟩
    obtain ⟨hpf, hph, _, hp'⟩ := path_cons hp
    have hne : (x != h) = true := by simpa using hx
    have h1 : UInt32.ofNat m + 1 = UInt32.ofNat (m + 1) := (UInt32.ofNat_add m 1).symm
    have hsp : spine (f :: c) = p :: spine c := by simp [spine, hpf]
    unfold rb_validate.loop2
    simp only [hne, ↓reduceIte, getD_rd, hpar]
    by_cases hm : (rd ns x).meta_ = 0
    · have e : m + nb ns (x :: spine (f :: c)) = m + 1 + nb ns (p :: spine c) := by
        simp only [nb, hsp, hm, ↓reduceIte]; omega
      simp only [hm, beq_self_eq_true, ↓reduceIte, pure_bind, h1, e]
      exact ih _ p (m + 1) fu hp' hph rfl (by simpa using hf)
    · have e : m + nb ns (x :: spine (f :: c)) = m + nb ns (p :: spine c) := by
        simp only [nb, hsp, hm, ↓reduceIte]; omega
      have hb : ((rd ns x).meta_ == 0) = false := by simpa using hm
      simp only [hb, Bool.false_eq_true, ↓reduceIte, pure_bind, e]
      exact ih _ p m fu hp' hph rfl (by simpa using hf)

/-- The checks of `rb_validate` at one hook, given the black count of its
path to the root: the new `ok` and the new `expected`. -/
def nodeChk (ns : Array TreeNode) (h y e blacks : UInt32) : Bool × UInt32 :=
  let ok1 : Bool := if (rd ns y).meta_ > 1 then false else true
  let ok2 : Bool :=
    if (rd ns y).meta_ = 1 ∧
        ((rd ns (rd ns y).left).meta_ ≠ 0 ∨ (rd ns (rd ns y).right).meta_ ≠ 0) then false else ok1
  if ((rd ns y).left == h || (rd ns y).right == h) = true then
    (if blacks ≠ (if e = NIL then blacks else e) then false else ok2, if e = NIL then blacks else e)
  else (ok2, e)

theorem loop1_false (ns : Array TreeNode) (h e x : UInt32) (f : Nat) :
    rb_validate.loop1 ns h false e x (f + 1) = some (ns, false, e, x) := by
  simp [rb_validate.loop1]

theorem step_eq {ns : Array TreeNode} {h y next e blacks : UInt32} {k : Nat} (hy : y ≠ h)
    (hloop : rb_validate.loop2 ns h 0 y k = some (blacks, h))
    (hafter : tree_after ns h y k = some (next, ns)) :
    rb_validate.loop1 ns h true e y (k + 1) =
      rb_validate.loop1 ns h (nodeChk ns h y e blacks).1 (nodeChk ns h y e blacks).2 next k := by
  rw [rb_validate.loop1]
  simp only [getD_rd]
  by_cases m1 : (rd ns y).meta_ > 1 <;> by_cases m2 : (rd ns y).meta_ = 1 <;>
    by_cases b1 : (rd ns (rd ns y).left).meta_ = 0 <;>
    by_cases b2 : (rd ns (rd ns y).right).meta_ = 0 <;>
    cases l1 : (rd ns y).left == h <;> cases l2 : (rd ns y).right == h <;>
    by_cases e1 : e = NIL <;> by_cases e2 : blacks = e <;>
    simp [nodeChk, hy, hloop, hafter, m1, m2, b1, b2, l1, l2, e1, e2]

/-- `expected` agrees with the black count `E`: it is unset (`NIL`) or
holds `E`. -/
def Agree (e : UInt32) (E : Nat) : Prop := e ≠ NIL → e.toNat = E

theorem nodeChk_spec {ns : Array TreeNode} {h y e : UInt32} {dy : Nat} (hdy : dy < 4294967295)
    {BL BR LF : Prop} (hbl : (rd ns (rd ns y).left).meta_ = 0 ↔ BL)
    (hbr : (rd ns (rd ns y).right).meta_ = 0 ↔ BR)
    (hlf : ((rd ns y).left = h ∨ (rd ns y).right = h) ↔ LF) :
    ((nodeChk ns h y e (UInt32.ofNat dy)).1 = true →
      ((rd ns y).meta_ = 0 ∨ ((rd ns y).meta_ = 1 ∧ BL ∧ BR)) ∧
        ∀ E, (Agree (nodeChk ns h y e (UInt32.ofNat dy)).2 E ↔ Agree e E ∧ (LF → dy = E))) ∧
    ((nodeChk ns h y e (UInt32.ofNat dy)).1 = false →
      ∀ E, Agree e E → ((rd ns y).meta_ = 0 ∨ ((rd ns y).meta_ = 1 ∧ BL ∧ BR)) →
        ¬ (LF → dy = E)) := by
  have hto : (UInt32.ofNat dy).toNat = dy := by
    rw [UInt32.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  have hnil : UInt32.ofNat dy ≠ NIL := by
    intro e
    have := congrArg UInt32.toNat e
    rw [hto] at this
    have hN : NIL.toNat = 4294967295 := rfl
    omega
  rw [← hbl, ← hbr, ← hlf]
  have hmeta : (rd ns y).meta_ = 0 ∨ (rd ns y).meta_ = 1 ∨ (rd ns y).meta_ > 1 := by
    by_cases m0 : (rd ns y).meta_ = 0
    · exact Or.inl m0
    by_cases m1 : (rd ns y).meta_ = 1
    · exact Or.inr (Or.inl m1)
    right; right
    have h0 : (rd ns y).meta_.toNat ≠ 0 := fun e => m0 (UInt32.toNat_inj.mp e)
    have h1 : (rd ns y).meta_.toNat ≠ 1 := fun e => m1 (UInt32.toNat_inj.mp e)
    exact UInt32.lt_iff_toNat_lt.mpr (by
      have : (1 : UInt32).toNat = 1 := rfl
      omega)
  have hagree : ∀ E, Agree (UInt32.ofNat dy) E ↔ dy = E := by
    intro E
    simp [Agree, hnil, hto]
  have hagN : ∀ E, Agree NIL E := fun E hne => absurd rfl hne
  have hgt : ¬ (0 : UInt32) > 1 := by decide
  have hgt1 : ¬ (1 : UInt32) > 1 := by decide
  have h01 : ¬ (0 : UInt32) = 1 := by decide
  have h10 : ¬ (1 : UInt32) = 0 := by decide
  have hbig : (rd ns y).meta_ > 1 → ¬ (rd ns y).meta_ = 0 ∧ ¬ (rd ns y).meta_ = 1 := by
    intro m
    exact ⟨fun e => by rw [e] at m; exact hgt m, fun e => by rw [e] at m; exact hgt1 m⟩
  by_cases lf : (rd ns y).left = h ∨ (rd ns y).right = h
  · have lfb : ((rd ns y).left == h || (rd ns y).right == h) = true := by simpa using lf
    by_cases e1 : e = NIL
    · subst e1
      rcases hmeta with m | m | m
      · simp [nodeChk, m, lfb, hgt, h01, hagree, hagN, lf]
      · by_cases b1 : (rd ns (rd ns y).left).meta_ = 0 <;>
          by_cases b2 : (rd ns (rd ns y).right).meta_ = 0 <;>
          simp [nodeChk, m, lfb, hgt1, h10, hagree, hagN, lf, b1, b2]
      · obtain ⟨m0, m1⟩ := hbig m
        simp [nodeChk, m, m0, m1, lfb]
    · have hage : ∀ E, Agree e E ↔ e.toNat = E := by
        intro E
        simp [Agree, e1]
      by_cases e2 : UInt32.ofNat dy = e
      · subst e2
        rcases hmeta with m | m | m
        · simp [nodeChk, m, lfb, hgt, h01, hagree, e1, lf]
        · by_cases b1 : (rd ns (rd ns y).left).meta_ = 0 <;>
            by_cases b2 : (rd ns (rd ns y).right).meta_ = 0 <;>
            simp [nodeChk, m, lfb, hgt1, h10, hagree, e1, lf, b1, b2]
        · obtain ⟨m0, m1⟩ := hbig m
          simp [nodeChk, m, m0, m1, lfb, e1]
      · have hne2 : ∀ E, e.toNat = E → ¬ dy = E := by
          intro E h1 h2
          apply e2
          rw [h2, ← h1]
          exact UInt32.ofNat_toNat
        simp only [nodeChk, lfb, ↓reduceIte, e1, ne_eq, e2, not_false_eq_true, Bool.false_eq_true,
          false_implies, true_and, forall_const, lf, hage]
        intro E h1 _ h2
        exact hne2 E h1 h2
  · have lfb : ((rd ns y).left == h || (rd ns y).right == h) = false := by simpa using lf
    rcases hmeta with m | m | m
    · simp [nodeChk, m, lfb, hgt, h01, lf]
    · by_cases b1 : (rd ns (rd ns y).left).meta_ = 0 <;>
        by_cases b2 : (rd ns (rd ns y).right).meta_ = 0 <;>
        simp [nodeChk, m, lfb, hgt1, h10, lf, b1, b2]
    · obtain ⟨m0, m1⟩ := hbig m
      simp [nodeChk, m, m0, m1, lfb]

/-- The color conditions `rb_validate` checks at every hook: black, or
red with two black children. -/
def Loc (ns : Array TreeNode) : T → Prop
  | .nil => True
  | .node l i r =>
    ((rd ns i).meta_ = 0 ∨ ((rd ns i).meta_ = 1 ∧ Black ns l ∧ Black ns r)) ∧ Loc ns l ∧ Loc ns r

/-- The black-count condition `rb_validate` checks: every hook of the
subtree with a missing child has `E` black hooks on its path to the root,
`d` of them above the subtree. -/
def Dep (ns : Array TreeNode) (E : Nat) : T → Nat → Prop
  | .nil, _ => True
  | .node l i r, d =>
    ((l = .nil ∨ r = .nil) → d + (if (rd ns i).meta_ = 0 then 1 else 0) = E) ∧
      Dep ns E l (d + (if (rd ns i).meta_ = 0 then 1 else 0)) ∧
      Dep ns E r (d + (if (rd ns i).meta_ = 0 then 1 else 0))

/-- The per-hook checks of `rb_validate` are the coloring invariant. -/
theorem chk_iff {ns : Array TreeNode} {E : Nat} : ∀ (t : T) (d : Nat),
    (Loc ns t ∧ Dep ns E t d) ↔ (Colored ns t ∧ (t ≠ .nil → d + bh ns t = E)) := by
  intro t
  induction t with
  | nil => intro d; simp [Loc, Dep, Colored]
  | node l i r ihl ihr =>
    intro d
    have hbl : l = .nil → bh ns l = 0 := fun e => by rw [e]; rfl
    have hbr : r = .nil → bh ns r = 0 := fun e => by rw [e]; rfl
    constructor
    · rintro ⟨⟨hc, hll, hlr⟩, hleaf, hdl, hdr⟩
      obtain ⟨hcl, hel⟩ := (ihl _).mp ⟨hll, hdl⟩
      obtain ⟨hcr, her⟩ := (ihr _).mp ⟨hlr, hdr⟩
      have e1 : d + (if (rd ns i).meta_ = 0 then 1 else 0) + bh ns l = E := by
        by_cases hn : l = .nil
        · rw [hbl hn]; exact hleaf (Or.inl hn)
        · exact hel hn
      have e2 : d + (if (rd ns i).meta_ = 0 then 1 else 0) + bh ns r = E := by
        by_cases hn : r = .nil
        · rw [hbr hn]; exact hleaf (Or.inr hn)
        · exact her hn
      refine ⟨⟨hc, by omega, hcl, hcr⟩, fun _ => ?_⟩
      rw [bh_node]
      omega
    · rintro ⟨⟨hc, hbh, hcl, hcr⟩, he⟩
      have he' := he (by simp)
      rw [bh_node] at he'
      obtain ⟨hll, hdl⟩ := (ihl (d + (if (rd ns i).meta_ = 0 then 1 else 0))).mpr
        ⟨hcl, fun _ => by omega⟩
      obtain ⟨hlr, hdr⟩ := (ihr (d + (if (rd ns i).meta_ = 0 then 1 else 0))).mpr
        ⟨hcr, fun _ => by omega⟩
      refine ⟨⟨hc, hll, hlr⟩, ?_, hdl, hdr⟩
      rintro (hn | hn)
      · have := hbl hn; omega
      · have := hbr hn; omega

theorem black_link {ns : Array TreeNode} {h : UInt32} (hb : (rd ns h).meta_ = 0) {s : T}
    {p x : UInt32} (hs : Shape ns h s p x) : (rd ns x).meta_ = 0 ↔ Black ns s := by
  cases s with
  | nil => simp only [Shape] at hs; simp [hs, hb, Black]
  | node l i r => simp only [Shape] at hs; rw [hs.1]; rfl

theorem nil_link {ns : Array TreeNode} {h : UInt32} {s : T} {p x : UInt32}
    (hs : Shape ns h s p x) : x = h ↔ s = .nil := by
  cases s with
  | nil => simp only [Shape] at hs; simp [hs]
  | node l i r => simp only [Shape] at hs; simp [hs.1, hs.2.1]

/-- The loop of `rb_validate` passes the subtree `s` with `ok` still true
and a new `expected`. -/
def WalkA (ns : Array TreeNode) (h : UInt32) (t s : T) (c : List Frame) (e : UInt32) : Prop :=
  ∃ e', (∀ k, t.height < k →
      rb_validate.loop1 ns h true e ((s.inorder ++ after c).head?.getD h) (k + s.inorder.length) =
        rb_validate.loop1 ns h true e' ((after c).head?.getD h) k) ∧
    Loc ns s ∧ ∀ E, (Agree e' E ↔ Agree e E ∧ Dep ns E s (nb ns (spine c)))

/-- The loop of `rb_validate` fails inside the subtree `s`. -/
def WalkB (ns : Array TreeNode) (h : UInt32) (t s : T) (c : List Frame) (e : UInt32) : Prop :=
  (∀ k, t.height < k → ∃ e' x',
      rb_validate.loop1 ns h true e ((s.inorder ++ after c).head?.getD h) (k + s.inorder.length) =
        some (ns, false, e', x')) ∧
    ∀ E, Agree e E → Loc ns s → ¬ Dep ns E s (nb ns (spine c))

theorem rb_walk {ns : Array TreeNode} {h : UInt32} {t : T} (ht : Tree ns h t)
    (hb : (rd ns h).meta_ = 0) : ∀ (s : T) (c : List Frame) (p x : UInt32) (e : UInt32),
    t = plug c s → Shape ns h s p x → Path ns h c p x h (rd ns h).left →
    WalkA ns h t s c e ∨ WalkB ns h t s c e := by
  intro s
  induction s with
  | nil =>
    intro c p x e _ _ _
    exact Or.inl ⟨e, fun k _ => by simp [T.inorder], trivial, fun E => by simp [Dep]⟩
  | node l i r ihl ihr =>
    intro c p x e ht' hs hp
    have hs' := hs
    simp only [Shape] at hs'
    obtain ⟨rfl, hyh, hysz, hpar, hl, hr⟩ := hs'
    have hpcl : Path ns h (.L x r :: c) x (rd ns x).left h (rd ns h).left :=
      ⟨rfl, hyh, hysz, rfl, hr, by rw [hpar]; exact hp⟩
    have hpcr : Path ns h (.R l x :: c) x (rd ns x).right h (rd ns h).left :=
      ⟨rfl, hyh, hysz, rfl, hl, by rw [hpar]; exact hp⟩
    have hht := height_plug c (.node l x r)
    rw [← ht'] at hht
    simp only [T.height] at hht
    have hlen := Tree.length_lt ht
    have hhl := height_le_length t
    have hsz := ht.size
    have hdy : nb ns (x :: spine c) < 4294967295 := by
      have := nb_le ns (x :: spine c)
      have h2 : (spine c).length = c.length := by simp [spine]
      simp only [List.length_cons] at this
      omega
    have hloop : ∀ k, t.height < k →
        rb_validate.loop2 ns h 0 x k = some (UInt32.ofNat (nb ns (x :: spine c)), h) := by
      intro k hk
      have h1 := blacks_loop ns h c p x 0 k hp hyh hpar (by omega)
      rw [Nat.zero_add] at h1
      exact h1
    have hin : t.inorder = (before c ++ l.inorder) ++ x :: (r.inorder ++ after c) := by
      rw [ht', inorder_plug]; simp [T.inorder]
    have hafter : ∀ k, t.height < k →
        tree_after ns h x k = some ((r.inorder ++ after c).head?.getD h, ns) :=
      fun k hk => tree_after_spec ht hin k hk
    have hbl := black_link hb hl
    have hbr := black_link hb hr
    have hlf : ((rd ns x).left = h ∨ (rd ns x).right = h) ↔ (l = .nil ∨ r = .nil) := by
      rw [nil_link hl, nil_link hr]
    have hstartl : ((T.node l x r).inorder ++ after c).head?.getD h =
        (l.inorder ++ after (.L x r :: c)).head?.getD h := by simp [T.inorder, after]
    have hnextl : (after (.L x r :: c)).head?.getD h = x := by simp [after]
    have hlenn : (T.node l x r).inorder.length = l.inorder.length + (r.inorder.length + 1) := by
      simp [T.inorder]
    rcases ihl (.L x r :: c) x _ e ht' hl hpcl with ⟨e1, hrunl, hlocl, hagl⟩ | ⟨hrunl, hnl⟩
    case inr =>
      right
      refine ⟨fun k hk => ?_, fun E hE hloc hdep => hnl E hE hloc.2.1 hdep.2.1⟩
      obtain ⟨e', x', he⟩ := hrunl (k + 1 + r.inorder.length) (by omega)
      refine ⟨e', x', ?_⟩
      rw [hstartl, hlenn, show k + (l.inorder.length + (r.inorder.length + 1)) =
        k + 1 + r.inorder.length + l.inorder.length by omega]
      exact he
    have hstep : ∀ k, t.height < k →
        rb_validate.loop1 ns h true e (((T.node l x r).inorder ++ after c).head?.getD h)
            (k + (T.node l x r).inorder.length) =
          rb_validate.loop1 ns h (nodeChk ns h x e1 (UInt32.ofNat (nb ns (x :: spine c)))).1
            (nodeChk ns h x e1 (UInt32.ofNat (nb ns (x :: spine c)))).2
            ((r.inorder ++ after c).head?.getD h) (k + r.inorder.length) := by
      intro k hk
      rw [hstartl, hlenn, show k + (l.inorder.length + (r.inorder.length + 1)) =
        (k + r.inorder.length + 1) + l.inorder.length by omega, hrunl _ (by omega), hnextl]
      exact step_eq hyh (hloop _ (by omega)) (hafter _ (by omega))
    obtain ⟨hT, hF⟩ := nodeChk_spec (h := h) (y := x) (e := e1) hdy hbl hbr hlf
    cases hb1 : (nodeChk ns h x e1 (UInt32.ofNat (nb ns (x :: spine c)))).1 with
    | false =>
      right
      refine ⟨fun k hk => ⟨(nodeChk ns h x e1 (UInt32.ofNat (nb ns (x :: spine c)))).2,
        (r.inorder ++ after c).head?.getD h, ?_⟩, fun E hE hloc hdep => ?_⟩
      · obtain ⟨f, hf⟩ : ∃ f, k + r.inorder.length = f + 1 := ⟨k + r.inorder.length - 1, by omega⟩
        rw [hstep k hk, hb1, hf, loop1_false]
      · exact hF hb1 E ((hagl E).mpr ⟨hE, hdep.2.1⟩) hloc.1 hdep.1
    | true =>
      obtain ⟨hlocn, hagn⟩ := hT hb1
      simp only [hb1] at hstep
      rcases ihr (.R l x :: c) x _ (nodeChk ns h x e1 (UInt32.ofNat (nb ns (x :: spine c)))).2 ht'
        hr hpcr with ⟨e3, hrunr, hlocr, hagr⟩ | ⟨hrunr, hnr⟩
      · left
        refine ⟨e3, fun k hk => ?_, ⟨hlocn, hlocl, hlocr⟩, fun E => ?_⟩
        · rw [hstep k hk]; exact hrunr k hk
        · rw [hagr E, hagn E, hagl E]
          constructor
          · rintro ⟨⟨⟨a, b⟩, c'⟩, d⟩; exact ⟨a, c', b, d⟩
          · rintro ⟨a, c', b, d⟩; exact ⟨⟨⟨a, b⟩, c'⟩, d⟩
      · right
        refine ⟨fun k hk => ?_, fun E hE hloc hdep =>
          hnr E ((hagn E).mpr ⟨(hagl E).mpr ⟨hE, hdep.2.1⟩, hdep.1⟩) hloc.2.2 hdep.2.2⟩
        obtain ⟨e', x', he⟩ := hrunr k hk
        exact ⟨e', x', by rw [hstep k hk]; exact he⟩

/-- `rb_validate` decides `Valid` together with the red-black coloring
invariant: with fuel for the step limit of `tree_validate` it returns,
leaves the hook array unchanged, and returns true exactly when the hook
array spells a valid tree that is `RedBlack`. -/
theorem rb_validate_decides {ns : Array TreeNode} {h : UInt32} (hsz : ns.size < 4294967296)
    (fuel : Nat) (hfuel : 3 * ns.size + 5 ≤ fuel) :
    ∃ b, rb_validate ns h fuel = some (b, ns) ∧
      (b = true ↔ ∃ t, Valid ns h t ∧ RedBlack ns h t) := by
  obtain ⟨b1, hb1, hiff⟩ := tree_validate_decides (h := h) hsz fuel hfuel
  unfold rb_validate
  simp only [hb1, getD_rd]
  cases b1 with
  | false =>
    refine ⟨false, by simp, ?_⟩
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro t hv
    exact absurd (hiff.mpr ⟨t, hv⟩) (by simp)
  | true =>
    obtain ⟨t, hv⟩ := hiff.mp rfl
    have huniq : ∀ t', Valid ns h t' → t' = t := fun t' hv' => tree_unique hv'.tree hv.tree
    have hroot := black_link hv.black hv.tree.shape
    have hlen := Tree.length_lt hv.tree
    have hhl := height_le_length t
    obtain ⟨k, hk⟩ : ∃ k, fuel = k + t.inorder.length := ⟨fuel - t.inorder.length, by omega⟩
    by_cases hrb : (rd ns (rd ns h).left).meta_ = 0
    · have hstart : (rd ns h).right = (t.inorder ++ after []).head?.getD h := by
        rw [hv.first]; simp [after]
      have hnext : (after ([] : List Frame)).head?.getD h = h := by simp [after]
      have hrbb : ((rd ns (rd ns h).left).meta_ == 0) = true := by simp [hrb]
      rcases rb_walk hv.tree hv.black t [] h (rd ns h).left NIL rfl hv.tree.shape ⟨rfl, rfl⟩ with
        ⟨e', hrun, hloc, hag⟩ | ⟨hrun, hno⟩
      · have hrun' := hrun k (by omega)
        obtain ⟨f, hf⟩ : ∃ f, k = f + 1 := ⟨k - 1, by omega⟩
        have hend : rb_validate.loop1 ns h true e' h (f + 1) = some (ns, true, e', h) := by
          simp [rb_validate.loop1]
        rw [hnext, ← hstart, ← hk, hf, hend] at hrun'
        refine ⟨true, ?_, ?_⟩
        · simp [hrbb, hrun']
        · simp only [true_iff]
          obtain ⟨E, hE⟩ : ∃ E, Agree e' E := by
            by_cases hn : e' = NIL
            · exact ⟨0, fun hne => absurd hn hne⟩
            · exact ⟨e'.toNat, fun _ => rfl⟩
          have hdep := ((hag E).mp hE).2
          exact ⟨t, hv, hv.black, hroot.mp hrb, ((chk_iff t 0).mp ⟨hloc, hdep⟩).1⟩
      · obtain ⟨e', x', hrun'⟩ := hrun k (by omega)
        rw [← hstart, ← hk] at hrun'
        refine ⟨false, ?_, ?_⟩
        · simp [hrbb, hrun']
        · simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
          intro t' hv' hrb'
          rw [huniq t' hv'] at hrb'
          have := (chk_iff (ns := ns) (E := 0 + bh ns t) t 0).mpr ⟨hrb'.colored, fun _ => rfl⟩
          exact hno _ (fun hne => absurd rfl hne) this.1 this.2
    · obtain ⟨f, hf⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      have hrbb : ((rd ns (rd ns h).left).meta_ == 0) = false := by simp [hrb]
      refine ⟨false, ?_, ?_⟩
      · simp [hrbb, hf, loop1_false]
      · simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
        intro t' hv' hrb'
        rw [huniq t' hv'] at hrb'
        exact hrb (hroot.mpr hrb'.root)

/-! ## The gap between the wrapped counts and `Counted` -/

/-- On a valid tree the non-overflowing count invariant is exactly "the
total weight is below `2 ^ 32`". -/
theorem Valid.counted_iff {ns : Array TreeNode} {h : UInt32} {t : T} (hv : Valid ns h t) :
    TreeRefinement.Counted ns t ↔ wsum ns t < 4294967296 := by
  rw [counted_iff_wrap hv.count hv.tree.shape]
  exact ⟨fun hc => hc.2, fun hw => ⟨hv.counted, hw⟩⟩

/-- Header 0, root 1 and its right child 2, both of weight `2 ^ 31`: the
stored count of the root is `2 ^ 32` modulo `2 ^ 32`, that is 0. -/
def gapNodes : Array TreeNode := #[
  { key := 2, parent := 0, left := 1, right := 1, meta_ := 0, count := 0, weight := 0 },
  { key := 10, parent := 0, left := 0, right := 2, meta_ := 0, count := 0, weight := 2147483648 },
  { key := 20, parent := 1, left := 0, right := 0, meta_ := 1, count := 2147483648,
    weight := 2147483648 }]

/-- `rb_validate` accepts `gapNodes` (evaluated on the extraction by the
kernel). -/
theorem gap_accepted : rb_validate gapNodes 0 20 = some (true, gapNodes) := by decide

theorem gap_tree : Tree gapNodes 0 (.node .nil 1 (.node .nil 2 .nil)) :=
  ⟨by decide, by decide, by simp [Shape, rd, gapNodes], by decide⟩

/-- No tree of `gapNodes` satisfies the non-overflowing count invariant:
the total weight is `2 ^ 32`. -/
theorem gap_not_counted (t : T) (ht : Tree gapNodes 0 t) : ¬ TreeRefinement.Counted gapNodes t := by
  rw [tree_unique ht gap_tree]
  intro hc
  have := hc.1
  simp [wsum, rd, gapNodes] at this

end Oak.Stdlib.Intrusive.TreeValidate
