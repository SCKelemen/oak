import Oak.SATCompaction

/-! The checked binary-recording prefix of `sat_delete_marked`, up to and
including evaluation of the print guard. A false guard reaches compaction
through an empty arm. -/
namespace Oak.SATPropagation.DeleteTrace

open Oak Backtrack RecordCopy

structure Physical (l : SatLayout) (a : Array UInt32) : Prop extends Compaction.Physical l a where
  activityRecord : l.cact_at.toNat + l.clause_cap.toNat ≤ l.record_at.toNat
  recordState : l.record_at.toNat + l.record_cap.toNat ≤ l.state_at.toNat

/-- The actual allocator puts the record after all clause arrays and before
the record cursor, overflow flag and other state words. -/
theorem allocated {v c s recCap : UInt32} {fuel : Nat} {l : SatLayout} (a : Array UInt32)
    (ok : Oak.CNFEmission.sat_allocation_fits v c s recCap fuel = some true)
    (made : sat_layout v c s recCap fuel = some l) (size : l.total.toNat ≤ a.size) : Physical l a := by
  refine ⟨Compaction.allocated a ok made size, ?_, ?_⟩ <;>
    have budget := (Oak.SolverAllocation.sat_admitted v c s recCap fuel).mp ok <;>
    unfold Oak.SolverAllocation.satWords at budget <;>
    simp only [sat_layout, Option.pure_def, Option.some.injEq] at made <;> subst l <;>
    simp (disch := omega) only [UInt32.toNat_add, UInt32.toNat_mul, UInt32.toNat_ofNat,
      Nat.reducePow, Nat.mod_eq_of_lt] <;> omega

def Writable (l : SatLayout) (q : Nat) : Prop :=
  (l.record_at.toNat ≤ q ∧ q < l.record_at.toNat + l.record_cap.toNat) ∨
  q = usedAt l ∨ q = onAt l ∨ q = overflowAt l

structure Frame (l : SatLayout) (a m : Array UInt32) : Prop where
  size : m.size = a.size
  read : ∀ q, ¬ Writable l q → m.getD q 0 = a.getD q 0

private theorem Frame.store {l a m} (f : Frame l a m) (i : Nat) (w : UInt32) (allowed : Writable l i) :
    Frame l a (m.setIfInBounds i w) := by
  refine ⟨by simp [f.size],fun q keep => ?_⟩
  have apart : i ≠ q := by rintro rfl; exact keep allowed
  exact (readAway _ apart).trans (f.read q keep)

/-- A single extracted scalar record call either appends a word and advances
the cursor, or clears recording and raises overflow. Both respect the frame. -/
private theorem record {l a m} (r : Physical l a) (f : Frame l a m) (w : UInt32) (fuel : Nat) :
    ∃ out, sat_record_word l m w fuel = some ((),out) ∧ Frame l a out := by
  have top := r.noWrap
  unfold heapCountAt at top
  have u := addAddr l.state_at ST_RECORD_USED (by change l.state_at.toNat+26 < 2^32; omega)
  have o := addAddr l.state_at ST_RECORD_ON (by change l.state_at.toNat+27 < 2^32; omega)
  have v := addAddr l.state_at ST_RECORD_OVERFLOW (by change l.state_at.toNat+30 < 2^32; omega)
  change (l.state_at+ST_RECORD_USED).toNat = usedAt l at u
  change (l.state_at+ST_RECORD_ON).toNat = onAt l at o
  change (l.state_at+ST_RECORD_OVERFLOW).toNat = overflowAt l at v
  simp only [sat_record_word,sat_state,sat_set,u,o,v,bind,Option.pure_def,Option.bind_some,decide_eq_true_eq]
  split
  next space =>
    have cap : (used l m).toNat < l.record_cap.toNat := space
    have rs := r.recordState
    have addr := addAddr l.record_at (used l m) (by omega)
    have d : Writable l (l.record_at + used l m).toNat := by
      rw [addr]; exact Or.inl ⟨by omega, by omega⟩
    exact ⟨_,rfl,(f.store _ w d).store _ _ (Or.inr (Or.inl rfl))⟩
  next full =>
    exact ⟨_,rfl,(f.store _ 0 (Or.inr (Or.inr (Or.inl rfl)))).store _ 1 (Or.inr (Or.inr (Or.inr rfl)))⟩

private theorem inc {i n : UInt32} (h : i < n) : (i+1).toNat = i.toNat+1 :=
  addAddr i 1 (by change i.toNat + 1 < 2^32; have h' : i.toNat < n.toNat := h; have := n.toNat_lt; omega)

private theorem countTotal (l : SatLayout) (a : Array UInt32) (n : UInt32) (fuel : Nat) (i count : UInt32)
    (enough : n.toNat-i.toNat < fuel) : ∃ j k, sat_delete_binary_trace.loop1 l a n i count fuel = some (j,k) := by
  induction fuel generalizing i count with
  | zero => omega
  | succ f ih =>
    rw [sat_delete_binary_trace.loop1]
    by_cases more : i < n
    · have h : i.toNat < n.toNat := more
      have next : n.toNat-(i+1).toNat < f := by rw [inc more]; omega
      simp only [more,decide_true,if_true]; split <;> exact ih (i+1) _ next
    · exact ⟨i,count,by simp [more]⟩

private theorem emitIDs {l a} (r : Physical l a) (n : UInt32) (fuel : Nat) (m : Array UInt32)
    (f : Frame l a m) (i : UInt32) (enough : n.toNat-i.toNat < fuel) :
    ∃ out j, sat_delete_binary_trace.loop2 l m n i fuel = some (out,j) ∧ Frame l a out := by
  induction fuel generalizing m i with
  | zero => omega
  | succ k ih =>
    rw [sat_delete_binary_trace.loop2]
    by_cases more : i < n
    · have h : i.toNat < n.toNat := more
      have next : n.toNat-(i+1).toNat < k := by rw [inc more]; omega
      simp only [more,decide_true,if_true]
      split
      next marked =>
        obtain ⟨m',run,fr⟩ := record r f (m.getD (l.ids_at+i).toNat 0) k
        simpa only [run,bind,Option.bind_some,Option.pure_def] using ih m' fr (i+1) next
      next keep => exact ih m f (i+1) next
    · exact ⟨m,i,by simp [more],f⟩

private theorem printAddr {l a} (r : Physical l a) :
    (l.state_at+ST_PRINT).toNat = l.state_at.toNat+29 := by
  have h := r.noWrap; unfold heapCountAt at h
  exact addAddr _ _ (by change l.state_at.toNat+29 < 2^32; omega)

private theorem stableState {l a} (r : Physical l a) (offset : Nat)
    (u : offset ≠ 26) (n : offset ≠ 27) (o : offset ≠ 30) : ¬ Writable l (l.state_at.toNat+offset) := by
  have sep := r.recordState
  unfold Writable usedAt onAt overflowAt; omega

theorem Frame.compaction {l a m} (f : Frame l a m) (r : Physical l a) : Compaction.TraceFrame l a m := by
  refine ⟨fun q hq => f.read q ?_,f.read _ (stableState r 3 (by decide) (by decide) (by decide))⟩
  have before := r.activityRecord; have after_ := r.recordState
  unfold Writable usedAt onAt overflowAt; omega

abbrev printFlag (l : SatLayout) (a : Array UInt32) := a.getD (l.state_at+ST_PRINT).toNat 0

/-- Return the original machine print flag comparison after producing the
binary deletion record. The frame includes overflow and an initially disabled
recorder; the enabled text-printing arm is beyond this projection. -/
theorem completes {l a} (r : Physical l a) (fuel : Nat) (enough : (ReduceLocks.clauses l a).toNat < fuel) :
    ∃ out, sat_delete_binary_trace l a fuel = some (printFlag l a == 1,out) ∧ Frame l a out := by
  let n := ReduceLocks.clauses l a
  have budget : n.toNat-(0 : UInt32).toNat < fuel := by simpa only [UInt32.toNat_zero,Nat.sub_zero] using enough
  obtain ⟨end_,marked,hCount⟩ := countTotal l a n fuel 0 0 budget
  have self : Frame l a a := ⟨rfl,fun _ _ => rfl⟩
  rw [sat_delete_binary_trace]
  simp only [sat_state,bind,Option.pure_def,Option.bind_some]
  change ∃ out, ((sat_delete_binary_trace.loop1 l a n 0 0 fuel).bind _) = some (_,out) ∧ Frame l a out
  rw [hCount]; simp only [Option.bind_some]
  split
  next recording =>
    obtain ⟨h1,one,f1⟩ := record r self 1 fuel
    obtain ⟨h2,two,f2⟩ := record r f1 (h1.getD (l.state_at+ST_NEXT_ID).toNat 0 - 1) fuel
    obtain ⟨h3,three,f3⟩ := record r f2 marked fuel
    obtain ⟨out,j,run,fr⟩ := emitIDs r n fuel h3 f3 0 budget
    change sat_delete_binary_trace.loop2 l h3 (a.getD (l.state_at+ST_CLAUSES).toNat 0) 0 fuel = _ at run
    have printEq : printFlag l out = printFlag l a := by
      simp only [printFlag,printAddr r]; exact fr.read _ (stableState r 29 (by decide) (by decide) (by decide))
    exact ⟨out,by simp only [one,two,three,run,Option.bind_some]; rw [show out.getD _ 0 = printFlag l a from printEq],fr⟩
  next off => exact ⟨a,rfl,self⟩

private theorem countBudget (l : SatLayout) (a : Array UInt32) (n : UInt32) (fuel : Nat)
    (i k : UInt32) {j v : UInt32} (run : sat_delete_binary_trace.loop1 l a n i k fuel = some (j,v)) :
    n.toNat-i.toNat < fuel := by
  induction fuel generalizing i k with
  | zero => contradiction
  | succ f ih =>
    by_cases more : i < n
    · simp only [sat_delete_binary_trace.loop1,more,decide_true,if_true] at run
      have next : n.toNat-(i+1).toNat < f := by split at run <;> exact ih (i+1) _ run
      rw [inc more] at next; omega
    · have h : ¬ i.toNat < n.toNat := more
      omega

/-- For a known execution result, the flag still reflects the input and every
read required by `Compaction.protected_ordered` is available in the frame. -/
theorem handoff {l a m fuel flag} (r : Physical l a)
    (run : sat_delete_binary_trace l a fuel = some (flag,m)) :
    flag = (printFlag l a == 1) ∧ Compaction.TraceFrame l a m := by
  have budget : (ReduceLocks.clauses l a).toNat < fuel := by
    simp only [sat_delete_binary_trace,sat_state,bind,Option.pure_def,Option.bind_some] at run
    cases h : sat_delete_binary_trace.loop1 l a (a.getD (l.state_at+ST_CLAUSES).toNat 0) 0 0 fuel with
    | none => simp only [h,Option.bind_none] at run; contradiction
    | some pair =>
      obtain ⟨i,v⟩ := pair
      simpa only [UInt32.toNat_zero,Nat.sub_zero] using countBudget _ _ _ _ _ _ h
  obtain ⟨out,h,frame⟩ := completes r fuel budget
  rw [run] at h
  obtain ⟨rfl,rfl⟩ : flag = (printFlag l a == 1) ∧ m = out := by simpa using h
  exact ⟨rfl,frame.compaction r⟩

/-- For binary certificates, the observed false guard skips the host printing
arm and the resulting arena supplies the production compaction trace premise. -/
theorem binary {l a} (r : Physical l a) (fuel : Nat) (enough : (ReduceLocks.clauses l a).toNat < fuel)
    (off : printFlag l a ≠ 1) :
    ∃ out, sat_delete_binary_trace l a fuel = some (false,out) ∧ Compaction.TraceFrame l a out := by
  obtain ⟨out,run,frame⟩ := completes r fuel enough
  exact ⟨out,by simpa only [beq_eq_false_iff_ne.mpr off] using run,frame.compaction r⟩

end Oak.SATPropagation.DeleteTrace
