import Oak.SATWatchLoad

/-! Signed words at the successful elimination mark. The extraction projects
the four arena writes of the checked `fits` arm in `sat_eliminate`. -/
namespace Oak.SATPropagation.SignedLookup

open WatchLoad

/-- The four observable writes of the production mark, including the wrapped
counter increment. Every other word of every tracked region retains its value. -/
theorem mark_reads {l m out v fuel} (p : Layout l m) (valid : v.toNat < l.vars.toNat)
    (run : sat_elimination_mark l m v fuel = some ((),out))
    (r : Region) (i : Nat) (hi : i < cap l r) :
    get l out r i =
      if r=.state ∧ i=24 then get l m .state 24 + 1
      else if r=.signed ∧ (i=2*v.toNat ∨ i=2*v.toNat+1) then 2
      else if r=.assign ∧ i=v.toNat then SAT_ELIMINATED else get l m r i := by
  have end_ := (p.limits .signed).2
  change l.literal_state_at.toNat+2*l.vars.toNat < 2^32 at end_
  have even : ((2:UInt32)*v).toNat = 2*v.toNat := by
    rw [UInt32.toNat_mul,UInt32.toNat_ofNat,Nat.mod_eq_of_lt (by omega : 2*v.toNat < 2^32)]
  have va := WatchLoad.address p .assign valid
  have ev := WatchLoad.address p .signed (i:=2*v) (by change _ < 2*l.vars.toNat; rw [even]; omega)
  change (l.literal_state_at+2*v).toNat = l.literal_state_at.toNat+(2*v).toNat at ev
  rw [even] at ev
  have odd : ((l.literal_state_at+2*v)+1).toNat = l.literal_state_at.toNat+(2*v.toNat+1) := by
    rw [UInt32.toNat_add,ev,UInt32.toNat_one, Nat.mod_eq_of_lt (by omega)]; omega
  have st := WatchLoad.address p .state (i:=ST_ELIMINATED) (by change 24 < 40; decide)
  change (l.state_at+ST_ELIMINATED).toNat = l.state_at.toNat+24 at st
  change (l.assign_at+v).toNat = _ at va
  let a := put l m .assign v.toNat SAT_ELIMINATED
  let b := put l a .signed (2*v.toNat) 2
  let c := put l b .signed (2*v.toNat+1) 2
  have cover0 : 2*v.toNat < cap l .signed := by change _ < 2*l.vars.toNat; omega
  have cover1 : 2*v.toNat+1 < cap l .signed := by change _ < 2*l.vars.toNat; omega
  have flag : 24 < cap l .state := by change 24 < 40; decide
  simp only [sat_elimination_mark,sat_set,sat_state,va,ev,odd,st,Option.pure_def,
    Option.bind_eq_bind,Option.bind_some,Option.some.injEq,Prod.mk.injEq,true_and] at run
  change put l c .state 24 (get l c .state 24 + 1) = out at run
  subst out
  have counter : get l c .state 24 = get l m .state 24 := by
    rw [write_read p (by simp [b,a,put]) .signed .state cover1 flag,
      write_read p (by simp [a,put]) .signed .state cover0 flag,write_read p rfl .assign .state valid flag]
    simp
  rw [counter,write_read p (by simp [a,b,c,put]) .state r flag hi,
    write_read p (by simp [a,b,put]) .signed r cover1 hi,write_read p (by simp [a,put]) .signed r cover0 hi,
    write_read p rfl .assign r valid hi]
  congr 1
  by_cases isSigned : r=.signed <;> by_cases isOdd : i=2*v.toNat+1 <;>
    by_cases isEven : i=2*v.toNat <;> simp [isSigned,isOdd,isEven]

/-- Marking a variable as eliminated makes both of its signed literals
ineligible in the search, while preserving the cached meaning of every other
variable (including previously eliminated ones). -/
theorem elimination {l m out v fuel} (p : Layout l m) (h : Coherent l m)
    (valid : v.toNat < l.vars.toNat) (run : sat_elimination_mark l m v fuel = some ((),out)) :
    Coherent l out := by
  intro w hw
  have limit : w.toNat < cap l .signed := by
    change w.toNat/2 < l.vars.toNat at hw; change _ < 2*l.vars.toNat; omega
  have ad := WatchLoad.address p .signed limit
  change (l.literal_state_at+w).toNat = _ at ad
  have signed := mark_reads p valid run .signed w.toNat limit
  have assign := mark_reads p valid run .assign (SATEnqueue.varIndex w) hw
  simp only [reduceCtorEq,false_and,true_and,if_false] at signed assign
  rw [read,ad]
  change get l out .signed w.toNat = encode (get l out .assign (SATEnqueue.varIndex w)) w
  rw [signed,assign]
  by_cases same : SATEnqueue.varIndex w = v.toNat
  · have pole : w.toNat=2*v.toNat ∨ w.toNat=2*v.toNat+1 := by unfold SATEnqueue.varIndex at same; omega
    rw [if_pos pole,if_pos same]
    have bit := UInt32.le_iff_toNat_le.mp (UInt32.and_le_right (a:=w) (b:=(1 : UInt32)))
    have cases : w &&& 1 = 0 ∨ w &&& 1 = 1 := by
      rw [← UInt32.toNat_inj, ← UInt32.toNat_inj]; simp at *; omega
    rcases cases with b | b <;> simp [encode,SAT_ELIMINATED,b]
  · have away : ¬(w.toNat=2*v.toNat ∨ w.toNat=2*v.toNat+1) := by unfold SATEnqueue.varIndex at same; omega
    rw [if_neg away,if_neg same]
    simpa only [read,ad,WatchLoad.get,addr,base] using h w hw

end Oak.SATPropagation.SignedLookup
