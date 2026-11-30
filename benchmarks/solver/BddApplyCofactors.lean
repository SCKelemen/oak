-- Appended to the Oak extraction by bdd_apply_cofactors.py.
open PhaseZero

theorem fold_eq (op x y : UInt32) (fuel : Nat) :
    fold op x y fuel = terminal_case op x y fuel := by
  by_cases regular : (1 < x ∧ 1 < y) ∧ 1 < (x ^^^ y)
  · obtain ⟨⟨hx, hy⟩, hd⟩ := regular
    have x0 : x ≠ 0 := by rintro rfl; exact (by decide : ¬(1 : UInt32) < 0) hx
    have x1 : x ≠ 1 := by rintro rfl; exact (by decide : ¬(1 : UInt32) < 1) hx
    have y0 : y ≠ 0 := by rintro rfl; exact (by decide : ¬(1 : UInt32) < 0) hy
    have y1 : y ≠ 1 := by rintro rfl; exact (by decide : ¬(1 : UInt32) < 1) hy
    have diff : x ≠ y := by rintro rfl; simp at hd
    have flip : x ≠ y ^^^ 1 := by
      rintro rfl
      rw [UInt32.xor_comm y 1, UInt32.xor_assoc] at hd
      simp at hd
    simp [fold, terminal_case, BDD_TRUE, BDD_FALSE, hx, hy, hd, x0, x1, y0, y1, diff, flip]
  · have guardFalse : (decide (1 < x) && decide (1 < y) && decide (1 < (x ^^^ y))) = false := by
      cases h : (decide (1 < x) && decide (1 < y) && decide (1 < (x ^^^ y))) with
      | false => rfl
      | true =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact (regular h).elim
    simp [fold, BDD_TRUE, guardFalse, terminal_case]


theorem cofactors_eq (l : Layout) (mem : Array UInt32) (cx cy : UInt32) (fuel : Nat) :
    current l mem cx cy fuel = prior l mem cx cy fuel := by
  unfold current prior
  dsimp only
  generalize mem.getD (l.var_at + (cx >>> (1 : UInt32))).toNat 0 = vx
  generalize mem.getD (l.var_at + (cy >>> (1 : UInt32))).toNat 0 = vy
  by_cases h : vx = vy
  · subst vy; simp
  · have neNat : vx.toNat ≠ vy.toNat := fun eq => h (UInt32.toNat_inj.mp eq)
    by_cases order : vx < vy
    · have lr : vx ≤ vy := by simp only [UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le] at order ⊢; omega
      have rl : ¬vy ≤ vx := by simp only [UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le] at order ⊢; omega
      have back : ¬vy < vx := by simp only [UInt32.lt_iff_toNat_lt] at order ⊢; omega
      simp [lr, rl, back, Ne.symm h]
    · have rl : vy ≤ vx := by simp only [UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le] at order ⊢; omega
      have lr : ¬vx ≤ vy := by simp only [UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le] at order ⊢; omega
      have back : vy < vx := by simp only [UInt32.lt_iff_toNat_lt] at order ⊢; omega
      simp [lr, rl, back, h]


private def startTrace : Array UInt32 := #[0,0,0,0,0,0,0]

private def mark (t : Array UInt32) (a : UInt32) : Array UInt32 :=
  let n := t.getD 0 0 + 1
  (t.setIfInBounds n.toNat a).setIfInBounds 0 n

private theorem observe_eq (m t : Array UInt32) (a : UInt32) (fuel : Nat) :
    observe m t a fuel = some (m.getD a.toNat 0, mark t a) := rfl

private def decodeLog (t : Array UInt32) : Option (List UInt32) :=
  let n := (t.getD 0 0).toNat
  if n < t.size then some ((t.toList.drop 1).take n) else none

private def reads (run : Option (Edges × Array UInt32)) : Option (List UInt32) :=
  run.bind fun p => decodeLog p.2

-- Indices and sums have the UInt32 arithmetic of the source. When both
-- variables match, the x pair is read before the y pair, even for aliases.
def expectedReads (l : Layout) (nx ny vx vy : UInt32) : List UInt32 :=
  [l.var_at + nx, l.var_at + ny] ++
    (if vx ≤ vy then [l.low_at + nx, l.high_at + nx] else []) ++
    (if vy ≤ vx then [l.low_at + ny, l.high_at + ny] else [])

def accessOrder (l : Layout) (mem : Array UInt32) (cx cy : UInt32) : List UInt32 :=
  let nx := cx >>> (1 : UInt32)
  let ny := cy >>> (1 : UInt32)
  expectedReads l nx ny (mem.getD (l.var_at + nx).toNat 0) (mem.getD (l.var_at + ny).toNat 0)

-- Keep the observation effect abstract while evaluating the two programs.
-- This equality accounts for every call, including calls with equal addresses.
private theorem log_order (l : Layout) (mem t : Array UInt32) (cx cy : UInt32) (fuel : Nat) :
    (current_reads l mem t cx cy fuel).map Prod.snd = some ((accessOrder l mem cx cy).foldl mark t) ∧
    (prior_reads l mem t cx cy fuel).map Prod.snd = some ((accessOrder l mem cx cy).foldl mark t) := by
  simp only [accessOrder,expectedReads,current_reads,prior_reads,observe_eq,Option.bind_eq_bind,
    Option.bind_some,Option.pure_def]
  generalize mark = step
  generalize mem.getD (l.var_at + (cx >>> (1 : UInt32))).toNat 0 = vx
  generalize mem.getD (l.var_at + (cy >>> (1 : UInt32))).toNat 0 = vy
  by_cases same : vx = vy
  · subst vy
    simp
  · by_cases order : vx < vy
    · have lr := UInt32.le_of_lt order
      have rl := UInt32.not_le.mpr order
      have back := UInt32.not_lt.mpr lr
      simp [lr, rl, back, Ne.symm same]
    · have rl := UInt32.not_lt.mp order
      have back : vy < vx := by
        have h : vx.toNat ≠ vy.toNat := fun eq => same (UInt32.toNat_inj.mp eq)
        simp only [UInt32.lt_iff_toNat_lt] at order ⊢
        omega
      have lr := UInt32.not_le.mpr back
      simp [lr, rl, back, same]

-- Normalize each tiny fixed log increment before the next one. This keeps
-- kernel reduction linear in the number of cells actually observed.
private theorem log1 (a : UInt32) : mark startTrace a = #[1,a,0,0,0,0,0] := rfl
private theorem log2 (a b : UInt32) : mark #[1,a,0,0,0,0,0] b = #[2,a,b,0,0,0,0] := rfl
private theorem log3 (a b c : UInt32) : mark #[2,a,b,0,0,0,0] c = #[3,a,b,c,0,0,0] := rfl
private theorem log4 (a b c d : UInt32) : mark #[3,a,b,c,0,0,0] d = #[4,a,b,c,d,0,0] := rfl
private theorem log5 (a b c d e : UInt32) : mark #[4,a,b,c,d,0,0] e = #[5,a,b,c,d,e,0] := rfl
private theorem log6 (a b c d e f : UInt32) : mark #[5,a,b,c,d,e,0] f = #[6,a,b,c,d,e,f] := rfl

private theorem decode_four (a b c d : UInt32) :
    decodeLog ([a,b,c,d].foldl mark startTrace) = some [a,b,c,d] := by
  simp only [List.foldl_cons, List.foldl_nil, log1, log2, log3, log4]
  rfl

private theorem decode_six (a b c d e f : UInt32) :
    decodeLog ([a,b,c,d,e,f].foldl mark startTrace) = some [a,b,c,d,e,f] := by
  simp only [List.foldl_cons, List.foldl_nil, log1, log2, log3, log4, log5, log6]
  rfl

private theorem recorded_order (l : Layout) (mem : Array UInt32) (cx cy : UInt32) :
    decodeLog ((accessOrder l mem cx cy).foldl mark startTrace) = some (accessOrder l mem cx cy) := by
  unfold accessOrder expectedReads
  dsimp only
  split <;> split
  · exact decode_six _ _ _ _ _ _
  · exact decode_four _ _ _ _
  · exact decode_four _ _ _ _
  · rename_i h k
    exact (k (UInt32.not_le.mp h |> UInt32.le_of_lt)).elim

theorem cofactor_reads (l : Layout) (mem : Array UInt32) (cx cy : UInt32) (fuel : Nat) :
    reads (current_reads l mem startTrace cx cy fuel) = some (accessOrder l mem cx cy) ∧
    reads (prior_reads l mem startTrace cx cy fuel) = some (accessOrder l mem cx cy) := by
  obtain ⟨cur,old⟩ := log_order l mem startTrace cx cy fuel
  have observed (r : Option (Edges × Array UInt32))
      (h : r.map Prod.snd = some ((accessOrder l mem cx cy).foldl mark startTrace)) :
      reads r = some (accessOrder l mem cx cy) := by
    cases r with
    | none => contradiction
    | some p =>
      have t := Option.some.inj h
      change decodeLog p.2 = _
      rw [t]
      exact recorded_order l mem cx cy
  exact ⟨observed _ cur, observed _ old⟩

-- Reads after the first invalid index are unobservable. In particular a
-- default value from a failed variable-word read cannot choose a later arm.
def checkedReads (size : Nat) (addresses : List UInt32) : List UInt32 × Option UInt32 :=
  (addresses.takeWhile (fun a => a.toNat < size), addresses.find? (fun a => size ≤ a.toNat))

theorem cofactor_checked_reads (l : Layout) (mem : Array UInt32) (cx cy : UInt32) (fuel : Nat) :
    let obs := fun (a : Option (List UInt32)) => a.map (checkedReads mem.size)
    obs (reads (current_reads l mem startTrace cx cy fuel)) =
      some (checkedReads mem.size (accessOrder l mem cx cy)) ∧
    obs (reads (prior_reads l mem startTrace cx cy fuel)) =
      some (checkedReads mem.size (accessOrder l mem cx cy)) := by
  obtain ⟨current, prior⟩ := cofactor_reads l mem cx cy fuel
  simp [current,prior]


private def testLayout : Layout := { (default : Layout) with var_at := 0, low_at := 2, high_at := 5 }

-- Equal variables select all four children. The x-high failure stops the
-- checked execution before the in-bounds y-low child is touched.
example : (reads (current_reads testLayout #[7,7,0,0,0] startTrace 0 2 0)).map (checkedReads 5) =
    some ([0,1,2], some 5) :=
  (cofactor_checked_reads testLayout #[7,7,0,0,0] 0 2 0).1.trans (by decide +kernel)

-- The second variable word itself faults, before either variable can select children.
example : (reads (prior_reads testLayout #[7] startTrace 0 2 0)).map (checkedReads 1) =
    some ([0], some 1) :=
  (cofactor_checked_reads testLayout #[7] 0 2 0).2.trans (by decide +kernel)

-- Both complemented edges can refer to the same node. Keep repeated reads.
example : reads (current_reads testLayout #[7,99,15,0,0,12] startTrace 0 1 0) =
    some [0,0,2,5,2,5] :=
  (cofactor_reads testLayout #[7,99,15,0,0,12] 0 1 0).1.trans (by decide +kernel)

run_cmd do
  for name in [``fold_eq, ``cofactors_eq, ``cofactor_reads, ``cofactor_checked_reads] do
    for axiomName in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "unexpected axiom {axiomName} in {name}"

#print axioms fold_eq
#print axioms cofactors_eq
#print axioms cofactor_reads
#print axioms cofactor_checked_reads
