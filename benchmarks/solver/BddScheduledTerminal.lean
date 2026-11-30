-- The accompanying driver appends this proof to the checked production Oak
-- extraction. Its actual_iteration theorem is rfl for every input and names
-- the two large alternatives which a fresh terminal cannot reach. Only the
-- result of the guarded pread is abstracted in this projection.
namespace Terminal.Equivalence
set_option pp.maxSteps 1000
set_option maxHeartbeats 300000

-- The scheduler's sixteen words follow a physically allocated first frame;
-- this excludes wraparound and the scheduler overwriting a frame operand.
structure Admitted (l : Layout) (m : Array UInt32) : Prop where
  separate : l.stack_at.toNat + 4 ≤ l.state_at.toNat
  stateFits : l.state_at.toNat + 16 ≤ m.size
  noWrap : l.state_at.toNat + 16 ≤ 2^32

def terminalValue (op x y : UInt32) : UInt32 := (terminal_case op x y 0).getD NONE

@[simp] private theorem terminal_eq (op x y fuel) :
    terminal_case op x y fuel = some (terminalValue op x y) := rfl

private theorem guard_off (op x y : UInt32) (ok : terminalValue op x y ≠ NONE) :
    ((decide (x > BDD_TRUE) && decide (y > BDD_TRUE)) && decide ((x ^^^ y) > (1:UInt32))) = false := by
  cases h : ((decide (x > BDD_TRUE) && decide (y > BDD_TRUE)) && decide ((x ^^^ y) > (1:UInt32))) with
  | false => rfl
  | true =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨hx,hy⟩,hd⟩ := h
    have nonzero (v : UInt32) (hv : v > BDD_TRUE) : v ≠ BDD_FALSE := by
      intro eq; subst v; exact (by decide : ¬BDD_TRUE < BDD_FALSE) hv
    have one (v : UInt32) (hv : v > BDD_TRUE) : v ≠ BDD_TRUE := by
      intro eq; subst v; exact (by decide : ¬BDD_TRUE < BDD_TRUE) hv
    have ne : x ≠ y := by
      intro eq; subst x; rw [UInt32.xor_self] at hd; exact (by decide : ¬(1:UInt32)<0) hd
    have nc : x ≠ y ^^^ 1 := by
      intro eq; subst x
      rw [UInt32.xor_comm y 1,UInt32.xor_assoc,UInt32.xor_self,UInt32.xor_zero] at hd
      exact (by decide : ¬(1:UInt32)<1) hd
    apply False.elim (ok _)
    simp [terminalValue,terminal_case,nonzero x hx,nonzero y hy,one x hx,one y hy,ne,nc]


private def frame (l : Layout) (m : Array UInt32) (op x y : UInt32) : Array UInt32 :=
  let m := m.setIfInBounds l.stack_at.toNat op
  let m := m.setIfInBounds (l.stack_at+1).toNat x
  let m := m.setIfInBounds (l.stack_at+2).toNat y
  m.setIfInBounds (l.stack_at+3).toNat 0

@[simp] private theorem push_eq (l m op x y k) : push_frame l m 0 op x y k = some ((),frame l m op x y) := by
  simp [push_frame,frame]

private theorem read_other {m : Array UInt32} (i j : Nat) (v : UInt32) (ne : i ≠ j) :
    (m.setIfInBounds i v).getD j 0 = m.getD j 0 := by
  simp [Array.getD_eq_getD_getElem?,ne]

-- Neither the fuel charge nor a real or latched cancellation may change an
-- operand saved in the disjoint first frame. The foreign read result and
-- all incoming polling state are arbitrary.
private theorem tick_read (s : UInt32) (m : Array UInt32) (en la : Bool)
    (ticks : UInt32) (sig : Bool) (polls : UInt32) (k q : Nat)
    (h8 : (s+STATE_FUEL).toNat ≠ q) (h9 : (s+STATE_PAUSED).toNat ≠ q) :
    ∀ ok out la' ticks' polls', work_tick s m en la ticks sig polls k = some (ok,out,la',ticks',polls') →
      out.getD q 0 = m.getD q 0 := by
  intro ok out la' ticks' polls' h
  cases hs : (m.getD (s+STATE_SCHEDULED).toNat 0 != 0) <;>
    cases hf : decide (m.getD (s+STATE_FUEL).toNat 0 > 0) <;>
    cases he : (en || la) <;>
    simp only [work_tick, work_tick_polled,charge_quantum,hs,hf,he,Bool.false_eq_true,if_false,if_true,
      pure,Bind.bind,Option.bind] at h
  all_goals
    try (injection h with h; cases h; solve | rfl | repeat' first | rw [read_other _ _ _ h8] | rw [read_other _ _ _ h9])
  all_goals
    cases hc : cancel_tick en la ticks sig polls k with
    | none => simp [hc] at h
    | some row =>
      obtain ⟨stopped,la1,ticks1,polls1⟩ := row
      cases stopped <;> simp only [hc,Bool.false_eq_true,if_false,if_true] at h <;> injection h with h <;> cases h
      all_goals first | rfl | repeat' first | rw [read_other _ _ _ h8] | rw [read_other _ _ _ h9]


private theorem addr (base : UInt32) (off : UInt32) (h : base.toNat + off.toNat < 2 ^ 32) :
    (base+off).toNat = base.toNat+off.toNat := by
  rw [UInt32.toNat_add,Nat.mod_eq_of_lt h]

private theorem frame_words (l m op x y) (a : Admitted l m) (i : UInt32)
    (hi : i.toNat < 4) :
    (frame l m op x y).getD (l.stack_at+i).toNat 0 =
      if i=3 then 0 else if i=2 then y else if i=1 then x else op := by
  obtain ⟨sep,sz,wrap⟩ := a
  have f1 := addr l.stack_at 1 (by simp; omega)
  have f2 := addr l.stack_at 2 (by simp; omega)
  have f3 := addr l.stack_at 3 (by simp; omega)
  have vi : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by
    simp only [←UInt32.toNat_inj]
    change i.toNat=0 ∨ i.toNat=1 ∨ i.toNat=2 ∨ i.toNat=3
    omega
  rcases vi with rfl|rfl|rfl|rfl <;>
    simp [frame,f1,f2,f3,show l.stack_at.toNat<m.size by omega,
      show l.stack_at.toNat+1<m.size by omega,show l.stack_at.toNat+2<m.size by omega,
      show l.stack_at.toNat+3<m.size by omega]

private theorem push_tick_words {l m op x y} (a : Admitted l m)
    {en la ticks sig polls k ok out la' ticks' polls'}
    (h : work_tick l.state_at (frame l m op x y) en la ticks sig polls k = some (ok,out,la',ticks',polls'))
    (i : UInt32) (hi : i.toNat<4) :
    out.getD (l.stack_at+i).toNat 0 = if i=3 then 0 else if i=2 then y else if i=1 then x else op := by
  obtain ⟨sep,sz,wrap⟩ := a
  have f := addr l.stack_at i (by omega)
  have s8 := addr l.state_at STATE_FUEL (by simp [STATE_FUEL]; omega)
  have s9 := addr l.state_at STATE_PAUSED (by simp [STATE_PAUSED]; omega)
  rw [tick_read _ _ _ _ _ _ _ _ _ (by rw [f,s8]; simp [STATE_FUEL]; omega)
    (by rw [f,s9]; simp [STATE_PAUSED]; omega) _ _ _ _ _ h]
  exact frame_words _ _ _ _ _ ⟨sep,sz,wrap⟩ _ hi

-- Nonterminals and pending frames invoke the original worker verbatim.
-- This equality also includes failure at any extraction recursion fuel.
theorem fallback (l m op x y en la ticks sig polls k)
    (miss : terminalValue op x y = NONE ∨ m.getD (l.state_at + STATE_SP).toNat 0 ≠ 0) :
    scheduled_binary l m op x y en la ticks sig polls k =
      bdd_apply l m op x y en la ticks sig polls k := by
  have guard : ((terminalValue op x y != NONE) && (m.getD (l.state_at+STATE_SP).toNat 0 == 0)) = false := by
    rcases miss with h|h
    · simp [h]
    · rw [beq_eq_false_iff_ne.mpr h]; simp
  unfold scheduled_binary
  rw [terminal_eq]
  simp only [pure,Bind.bind,Option.bind,guard,Bool.false_eq_true,if_false]
  cases bdd_apply l m op x y en la ticks sig polls k with
  | none => rfl
  | some row => obtain ⟨_,_,_,_,_⟩ := row; rfl


private theorem at_zero (l m op en la ticks sig polls r k) :
    bdd_apply.loop1 l m op en la ticks sig polls r 0 (k+1) = some (m,la,ticks,polls,r,0) := by
  simp [bdd_apply.loop1]

private theorem inner_zero (l m op r left k) :
    bdd_apply.loop2 l m op r 0 left (k+1) = some (m,r,0,left) := by
  simp [bdd_apply.loop2]

private theorem available (s : UInt32) (m : Array UInt32) (enabled : Bool) (ticks : UInt32) (fuel : Nat) :
    ∃ extra : UInt32, apply_batch_extra s m enabled ticks fuel = some (extra,m) ∧ extra.toNat ≤ 4095 := by
  let limit : UInt32 := if enabled then (if ticks < 4095 then 4095-ticks else 0) else 4095
  have bound : limit.toNat ≤ 4095 := by
    cases enabled <;> simp only [limit,Bool.false_eq_true,if_false,if_true]
    · decide
    · split
      · rename_i h
        rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_of_lt h)]
        change 4095 - ticks.toNat ≤ 4095
        omega
      · decide
  let credit := m.getD (s+STATE_FUEL).toNat 0
  let extra := if m.getD (s+STATE_SCHEDULED).toNat 0 != 0 then (if credit < limit then credit else limit) else limit
  refine ⟨extra,?_,?_⟩
  · cases enabled <;> simp only [apply_batch_extra,extra,credit,limit,Option.pure_def,Option.bind_eq_bind,
      Option.bind_some,Bool.false_eq_true,if_false,if_true]
    all_goals split <;> simp_all
    all_goals
      have pair (p : Prop) [Decidable p] (v w : UInt32) :
          ((if p then some v else some w).bind fun n => some (n,m)) =
            some ((if p then v else w),m) := by split <;> rfl
      apply pair
  · unfold extra
    split
    · split
      · rename_i h; have := UInt32.lt_iff_toNat_lt.mp h; omega
      · exact bound
    · exact bound

private theorem charge_zero (s m en ticks k) :
    apply_charge_extra s m 0 en ticks k = some ((),m,ticks) := by simp [apply_charge_extra]

-- A paid outer tick enters a nonempty batch. Its only transition is the
-- fresh terminal (or the exceeded arm), which empties the stack. The exact
-- number of extra transitions left is unchanged and the deferred charge is zero.
private theorem terminal_batch (l : Layout) (m : Array UInt32) (op x y result extra : UInt32) (k : Nat)
    (bound : extra.toNat ≤ 4095) (hf : terminalValue op x y ≠ NONE)
    (phase : m.getD (l.stack_at+3).toNat 0 = 0)
    (left : m.getD (l.stack_at+1).toNat 0 = x) (right : m.getD (l.stack_at+2).toNat 0 = y) :
    bdd_apply.loop2 l m op result 1 (extra+1) (k+2) =
      some (m, if m.getD (l.state_at+STATE_EXCEEDED).toNat 0 != 0 then BDD_FALSE else terminalValue op x y,0,extra) := by
  have pos : 0 < extra+1 := by
    rw [UInt32.lt_iff_toNat_lt,UInt32.toNat_add]
    change 0 < (extra.toNat+1)%4294967296
    omega
  have dec : extra + 1 - 1 = extra := by simp
  rw [actual_iteration]
  unfold iteration
  simp only [pos,decide_true,show decide ((1:UInt32)>0)=true by decide,Bool.true_and,if_true,dec]
  let base := l.stack_at + ((1:UInt32)-1) * FRAME_WORDS
  have root : base = l.stack_at := by simp [base]
  have zeroPhase : (m.getD (base+3).toNat 0 == 0) = true := by rw [root,phase]; rfl
  have gx : m.getD (base+1).toNat 0 = x := by rw [root,left]
  have gy : m.getD (base+2).toNat 0 = y := by rw [root,right]
  cases ex : (m.getD (l.state_at+STATE_EXCEEDED).toNat 0 != 0)
  · rw [if_neg (by decide : ¬false = true),if_pos zeroPhase]
    rw [if_neg (show ¬((decide (m.getD (base+1).toNat 0 > BDD_TRUE) &&
        decide (m.getD (base+2).toNat 0 > BDD_TRUE)) &&
        decide ((m.getD (base+1).toNat 0 ^^^ m.getD (base+2).toNat 0) > (1:UInt32))) = true by
        rw [gx,gy,guard_off op x y hf]; decide)]
    rw [show terminal_case op (m.getD (base+1).toNat 0) (m.getD (base+2).toNat 0) (k+1) =
            some (terminalValue op x y) by rw [gx,gy,terminal_eq]]
    dsimp only [pure,Bind.bind,Option.bind]
    rw [if_pos (bne_iff_ne.mpr hf : (terminalValue op x y != NONE) = true)]
    dsimp only [pure,Bind.bind,Option.bind]
    rw [show (1:UInt32)-1=0 by decide,inner_zero]
    rfl
  · simp only [if_true,pure,Bind.bind,Option.bind,inner_zero]

-- Three units of extraction recursion suffice for the nested batch guard,
-- its empty-stack exit and the outer guard. The arena's actual STATE_FUEL is arbitrary.
theorem scheduled_eq (l m op x y en la ticks sig polls k) (a : Admitted l m) :
    scheduled_binary l m op x y en la ticks sig polls (k+3) =
      bdd_apply l m op x y en la ticks sig polls (k+3) := by
  by_cases hf : terminalValue op x y = NONE
  · exact fallback _ _ _ _ _ _ _ _ _ _ _ (.inl hf)
  by_cases pending : m.getD (l.state_at + STATE_SP).toNat 0 ≠ 0
  · exact fallback _ _ _ _ _ _ _ _ _ _ _ (.inr pending)
  have fresh := Classical.byContradiction pending
  have enter : ((terminalValue op x y != NONE) && (m.getD (l.state_at+STATE_SP).toNat 0 == 0)) = true := by
    rw [fresh]; simp [hf]
  unfold scheduled_binary
  rw [terminal_eq]
  simp only [pure,Bind.bind,Option.bind,enter,if_true,push_eq]
  rw [bdd_apply,fresh]
  simp only [show decide ((0:UInt32)>0)=false by decide,Bool.false_eq_true,if_false,push_eq,pure,Bind.bind,Option.bind]
  conv => rhs; rw [bdd_apply.loop1]
  simp only [show decide ((1:UInt32)>0)=true by decide,if_true]
  cases ht : work_tick l.state_at (frame l m op x y) en la ticks sig polls (k+2) with
  | none =>
    have h2 : work_tick l.state_at (frame l m op x y) en la ticks sig polls (k+3) = none := ht
    rw [h2]; rfl
  | some row =>
    obtain ⟨stepped,out,stopped,ticks',polls'⟩ := row
    have h2 : work_tick l.state_at (frame l m op x y) en la ticks sig polls (k+3) = _ := ht
    have hx := push_tick_words a ht 1 (by decide)
    have hy := push_tick_words a ht 2 (by decide)
    have hp := push_tick_words a ht 3 (by decide)
    simp only [show (1:UInt32) ≠ 3 by decide,show (1:UInt32) ≠ 2 by decide,
      show (2:UInt32) ≠ 3 by decide,if_true,if_false] at hx hy hp
    obtain ⟨extra,avail,bound⟩ := available l.state_at out en ticks' (k+2)
    have batch := terminal_batch l out op x y BDD_FALSE extra k bound hf hp hx hy
    rw [h2]
    cases stepped <;> cases stopped <;>
      dsimp only [pure,Bind.bind,Option.bind,exceeded] <;>
      simp only [Bool.false_eq_true,if_false,if_true,Bool.true_and,Bool.false_and,
        Bool.false_or,Bool.true_or,avail,batch,UInt32.sub_self,charge_zero,at_zero]
    all_goals cases ex : (out.getD (l.state_at+STATE_EXCEEDED).toNat 0 != 0) <;> rfl

-- Two units used to suffice for the unbatched worker. In this admitted empty,
-- unscheduled arena the fresh terminal succeeds at two, while the actual
-- nested worker exhausts its model recursion after completing its first step.
private def controlLayout : Layout := { (default : Layout) with state_at := 4 }
private def controlArena := Array.replicate 20 (0 : UInt32)
example : Admitted controlLayout controlArena := ⟨by decide,by decide,by decide⟩
example : (scheduled_binary controlLayout controlArena OP_AND 0 0 false false 0 false 0 2).isSome = true ∧
    (bdd_apply controlLayout controlArena OP_AND 0 0 false false 0 false 0 2).isNone = true ∧
    (bdd_apply controlLayout controlArena OP_AND 0 0 false false 0 false 0 3).isSome = true := by decide +kernel

#print axioms fallback
#print axioms scheduled_eq
end Terminal.Equivalence
