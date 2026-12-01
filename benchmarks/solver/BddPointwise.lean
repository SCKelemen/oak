namespace Packet.Equivalence

private theorem written (a : Array UInt32) (i j : Nat) (v : UInt32) (ok : i < a.size) :
    (a.setIfInBounds i v).getD j 0 = if j = i then v else a.getD j 0 := by
  by_cases same : j = i
  · subst j; simp [Array.getD_eq_getD_getElem?, ok]
  · simp [same,Array.getD_eq_getD_getElem?,Array.getElem?_setIfInBounds_ne (Ne.symm same)]

private theorem incNat {i w : UInt32} (lt : i < w) : (i+1).toNat = i.toNat+1 := by
  have h := UInt32.lt_iff_toNat_lt.mp lt
  have bound := w.toNat_lt
  simp [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega : i.toNat+1 < 2^32)]

def lane (op : UInt32) (a b : Bits) (j : Nat) : UInt32 :=
  (terminal_case op (a.at_.getD j 0) (b.at_.getD j 0) 0).getD NONE

/-- The actual check-and-fill loop succeeds on any interval of folding lanes. It writes
exactly the scalar terminal for each covered index, preserving every other output cell. -/
theorem scan (f : Nat) (op : UInt32) (a b : Bits) (w i : UInt32) (out : Bits)
    (start : i ≤ w) (width : w.toNat ≤ out.at_.size) (fuel : w.toNat-i.toNat < f)
    (folds : ∀ j, i.toNat ≤ j → j < w.toNat → lane op a b j ≠ NONE) :
    ∃ bits, pointwise.loop1 op a b w out i true f = some (bits,w,true) ∧
      ∀ j, bits.at_.getD j 0 = if i.toNat ≤ j ∧ j < w.toNat then lane op a b j else out.at_.getD j 0 := by
  induction f generalizing i out with
  | zero => omega
  | succ f ih =>
    by_cases h : i < w
    · have lt := UInt32.lt_iff_toNat_lt.mp h
      have inc := incNat h
      let v := lane op a b i.toNat
      let next := { out with at_ := out.at_.setIfInBounds i.toNat v }
      have hv : v ≠ NONE := folds i.toNat (by omega) lt
      have lookup : next.at_.getD i.toNat 0 = v := by simp [next, written _ _ _ _ (by omega : i.toNat < out.at_.size)]
      have step : terminal_case op (a.at_.getD i.toNat 0) (b.at_.getD i.toNat 0) f = some v := rfl
      obtain ⟨bits, run, read⟩ := ih (i+1) next (UInt32.le_iff_toNat_le.mpr (by omega)) (by simpa [next] using width) (by omega) (by intro j lo hi; exact folds j (by omega) hi)
      refine ⟨bits, ?_, ?_⟩
      · rw [pointwise.loop1]; simp only [h, decide_true, Bool.true_and, if_true, step]
        change pointwise.loop1 op a b w next (i+1) (next.at_.getD i.toNat 0 != NONE) f = _
        have yes : (v != NONE) = true := by simpa only [bne_iff_ne] using hv
        rw [lookup,yes]; exact run
      · intro j; rw [read, inc]; unfold next
        rw [written _ _ _ _ (by omega : i.toNat < out.at_.size)]
        by_cases sameIndex : j=i.toNat
        · subst j; simp [v, lt]
        · by_cases inside : i.toNat ≤ j ∧ j<w.toNat
          · have after : i.toNat + 1 ≤ j := by omega
            simp [inside, after]
          · have beyond : ¬ (i.toNat+1≤j ∧ j<w.toNat) := by omega
            simp [inside,beyond,sameIndex]
    · have eq : i = w := by
        apply UInt32.toNat_inj.mp
        have := UInt32.le_iff_toNat_le.mp start
        have hn : ¬ i.toNat < w.toNat := fun hi => h (UInt32.lt_iff_toNat_lt.mpr hi)
        omega
      subst i; exact ⟨out, by simp [pointwise.loop1], by intro j; rw [if_neg (by omega)]⟩

/-- The real tape loop overwrites exactly the selected contiguous transcript interval,
including a final cell at the end of the allocation. -/
theorem transcript (f : Nat) (l : Layout) (mem : Array UInt32) (out : Bits) (w i cursor : UInt32)
    (start : i ≤ w) (space : l.total.toNat + cursor.toNat + w.toNat ≤ mem.size)
    (nowrap : l.total.toNat + cursor.toNat + w.toNat < 2^32) (fuel : w.toNat-i.toNat < f) :
    ∃ after, pointwise.loop2 l mem w out i cursor f = some (after,w) ∧ ∀ j,
      after.getD j 0 = if l.total.toNat+cursor.toNat+i.toNat ≤ j ∧ j < l.total.toNat+cursor.toNat+w.toNat
        then out.at_.getD (j-(l.total.toNat+cursor.toNat)) 0 else mem.getD j 0 := by
  induction f generalizing i mem with
  | zero => omega
  | succ f ih =>
    by_cases h : i<w
    · have lt := UInt32.lt_iff_toNat_lt.mp h
      have inc := incNat h
      let atWord := l.total.toNat+cursor.toNat+i.toNat
      let v := out.at_.getD i.toNat 0
      let next := mem.setIfInBounds atWord v
      have addr : ((l.total+cursor)+i).toNat = atWord := by
        simp [UInt32.toNat_add,atWord,Nat.mod_eq_of_lt (by omega : l.total.toNat+cursor.toNat < 2^32),Nat.mod_eq_of_lt (by omega : l.total.toNat+cursor.toNat+i.toNat < 2^32)]
      obtain ⟨after, run, read⟩ := ih next (i+1) (UInt32.le_iff_toNat_le.mpr (by omega)) (by simpa [next] using space) (by omega)
      refine ⟨after, ?_, ?_⟩
      · simpa only [pointwise.loop2, h, decide_true, if_true, addr, next, v] using run
      · intro j; rw [read, inc]; unfold next
        rw [written _ _ _ _ (by dsimp [atWord]; omega)]
        by_cases same : j=atWord
        · subst j; simp [atWord,v,lt]
        · by_cases inside : l.total.toNat+cursor.toNat+i.toNat ≤ j ∧ j<l.total.toNat+cursor.toNat+w.toNat
          · have tail : l.total.toNat+cursor.toNat+(i.toNat+1) ≤ j := by dsimp [atWord] at same; omega
            simp [inside,tail]
          · have outside : ¬ (l.total.toNat+cursor.toNat+(i.toNat+1) ≤ j ∧ j<l.total.toNat+cursor.toNat+w.toNat) := by omega
            simp [inside,outside,same]
    · have eq : i = w := by
        apply UInt32.toNat_inj.mp
        have := UInt32.le_iff_toNat_le.mp start
        have hn : ¬ i.toNat < w.toNat := fun hi => h (UInt32.lt_iff_toNat_lt.mpr hi)
        omega
      subst i; exact ⟨mem, by simp [pointwise.loop2], by intro j; rw [if_neg (by omega)]⟩


private theorem halted (op : UInt32) (a b : Bits) (w : UInt32) (out bits : Bits) (i j : UInt32) (f : Nat) :
    pointwise.loop1 op a b w out i false f ≠ some (bits,j,true) := by cases f <;> simp [pointwise.loop1]

/-- A completed fast scan cannot hide a nonfolding lane, even when it appears last. -/
theorem scan_only_folds (f : Nat) (op : UInt32) (a b : Bits) (w i j : UInt32) (out bits : Bits)
    (start : i ≤ w) (width : w.toNat ≤ out.at_.size)
    (run : pointwise.loop1 op a b w out i true f = some (bits,j,true)) :
    j = w ∧ ∀ q, i.toNat ≤ q → q < w.toNat → lane op a b q ≠ NONE := by
  induction f generalizing i out with
  | zero => simp [pointwise.loop1] at run
  | succ f ih =>
    by_cases h : i<w
    · have lt := UInt32.lt_iff_toNat_lt.mp h
      have inc := incNat h
      let v := lane op a b i.toNat
      let next := {out with at_ := out.at_.setIfInBounds i.toNat v}
      have step : terminal_case op (a.at_.getD i.toNat 0) (b.at_.getD i.toNat 0) f = some v := rfl
      rw [pointwise.loop1] at run; simp only [h,decide_true,Bool.true_and,if_true,step] at run
      change pointwise.loop1 op a b w next (i+1) (next.at_.getD i.toNat 0 != NONE) f = _ at run
      have read : next.at_.getD i.toNat 0 = v := by simp [next,written _ _ _ _ (by omega : i.toNat < out.at_.size)]
      rw [read] at run
      by_cases good : v = NONE
      · rw [good] at run; exact False.elim (halted _ _ _ _ _ _ _ _ _ run)
      · have yes : (v != NONE) = true := by simpa only [bne_iff_ne] using good
        rw [yes] at run
        obtain ⟨eq,ok⟩ := ih (i+1) next (UInt32.le_iff_toNat_le.mpr (by omega)) (by simpa [next] using width) run
        refine ⟨eq,?_⟩; intro q lo hi; by_cases eqi : q=i.toNat
        · simpa [eqi] using good
        · exact ok q (by omega) hi
    · simp [pointwise.loop1,h] at run
      have eq : i = w := by
        apply UInt32.toNat_inj.mp; have := UInt32.le_iff_toNat_le.mp start
        have hn : ¬ i.toNat < w.toNat := fun hi => h (UInt32.lt_iff_toNat_lt.mpr hi); omega
      exact ⟨run.2.symm.trans eq,by subst i; intro q lo hi; omega⟩

private abbrev cell (l : Layout) (m : Array UInt32) (k : UInt32) := m.getD (l.state_at+k).toNat 0

/-- The state after appending the transcript, before charging the packet. Only the
four words most recently written by push_frame and the three published state cells change. -/
def publish (l : Layout) (tape : Array UInt32) (w cursor op x y result : UInt32) : Array UInt32 :=
  let frame := tape.setIfInBounds l.stack_at.toNat op
  let frame := frame.setIfInBounds (l.stack_at+1).toNat x
  let frame := frame.setIfInBounds (l.stack_at+2).toNat y
  let frame := frame.setIfInBounds (l.stack_at+3).toNat 0
  let saved := frame.setIfInBounds (l.state_at+STATE_RESULT).toNat result
  (saved.setIfInBounds (l.state_at+STATE_CURSOR).toNat (cursor+w)).setIfInBounds
    (l.state_at+STATE_RECORDED).toNat (cursor+w)

/-- The complete extracted fast path publishes the final root, both cursors, and
exact charge. The residual scalar dispatch is unreachable under these premises. -/
theorem completed (f : Nat) (l : Layout) (mem tape : Array UInt32) (op w window : UInt32)
    (a b bits : Bits) (enabled : Bool) (ticks : UInt32)
    (kind : op ≤ OP_XOR) (positive : w > 0) (width : w ≤ 64)
    (scheduled : cell l mem STATE_SCHEDULED ≠ 0) (bdd : cell l mem STATE_MODE ≠ 1)
    (running : cell l mem STATE_PAUSED = 0) (underBudget : cell l mem STATE_EXCEEDED = 0)
    (fresh : cell l mem STATE_SP = 0)
    (frontier : cell l mem STATE_CURSOR = cell l mem STATE_RECORDED)
    (room : cell l mem STATE_CURSOR ≤ REPLAY_WORDS-w)
    (available : apply_batch_extra l.state_at mem enabled ticks f = some (window,mem)) (enough : w ≤ window)
    (checked : pointwise.loop1 op a b w default 0 true f = some (bits,w,true))
    (copied : pointwise.loop2 l mem w bits 0 (cell l mem STATE_CURSOR) f = some (tape,w)) :
    let last := (w-1).toNat
    let published := publish l tape w (cell l mem STATE_CURSOR) op (a.at_.getD last 0) (b.at_.getD last 0) (bits.at_.getD last 0)
    pointwise l mem op a b w enabled false ticks f = (do
      let (_,charged,t) ← apply_charge_extra l.state_at published w enabled ticks f
      pure (bits,charged,t)) := by
  have s1 : (cell l mem STATE_SCHEDULED != 0) = true := by simpa only [bne_iff_ne] using scheduled
  have s2 : (cell l mem STATE_MODE != 1) = true := by simpa only [bne_iff_ne] using bdd
  have s3 : (cell l mem STATE_CURSOR == cell l mem STATE_RECORDED) = true := by simp [frontier]
  simp only [cell] at *
  simp only [pointwise, paused, exceeded, kind, positive, width, decide_true, s1, s2, running,
    underBudget, fresh, s3, room, available, enough, checked, copied, Bool.true_and,
    bne_self_eq_false, Bool.not_false, beq_self_eq_true, if_true, pure,
    bind, Option.bind, push_frame, publish, UInt32.zero_mul, UInt32.add_zero]
  generalize apply_charge_extra _ _ _ _ _ _ = charge
  cases charge <;> rfl

end Packet.Equivalence
#print axioms Packet.Equivalence.scan
#print axioms Packet.Equivalence.transcript
#print axioms Packet.Equivalence.scan_only_folds
#print axioms Packet.Equivalence.completed
