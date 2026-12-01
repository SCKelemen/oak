import Oak.BDDUniqueARM64Paths
import Oak.BDDUniqueProbeBound
import Oak.BDDUnique

/-! Totality of the selected ARM64 mk on an admitted, physically represented
diagram arena. Dynamic fetch at the current program counter determines every
loop branch. Caller inputs supply neither the return case nor a probe path. -/
set_option autoImplicit false
namespace Oak.BDDUnique.ARM64Total
open Oak.AArch64BitwiseFunction (Registers)
open Oak.AArch64SpillMemory (Memory)
open Oak.CNFEmission (Layout)
open Oak.LRATHeaderMemory (Represents)
open ARM64Key (read)
open ARM64Run (Code Segment)

structure Result where
  regs : Registers
  sp : Nat
  target : BitVec 64
  mem : Memory
  buckets : Nat

private def returned (origin : BitVec 64) (s : ARM64Entry.State) (buckets : Nat) : Result :=
  ⟨s.regs,s.sp,origin+s.pc,s.mem,buckets⟩

/-- At most 30 decoded loop transitions per miss, and at most 45 in the
final iteration. The transition count excludes entry and the return tail.
The result records each actual bucket-load visit, including the final one. -/
def run (origin : BitVec 64) (slots : Nat) (input : ARM64Entry.State)
    (code := ARM64Probe.image) : Option Result := do
  let entry ← ARM64Entry.run ARM64Entry.image origin 11 input
  if entry.pc=48 then
    return returned origin (← ARM64Entry.run ARM64Entry.image origin 11 entry) 0
  guard (entry.pc=60)
  let s := ARM64Entry.keyState origin entry
  let start ← ARM64Probe.keyHeader entry.mem s
  let (seen,r,m) ← ARM64Run.loop code (45*slots) (0,start,entry.mem)
  let tail := s.pc+BitVec.ofNat 64 ARM64Hit.tailOffset
  return returned tail (← ARM64Hit.epilogue code tail m s.sp.toNat r) seen

private theorem equal_run {origin slots input mid out}
    (opened : ARM64Entry.run ARM64Entry.image origin 11 input=some mid)
    (whereAt : mid.pc=48) (complete : ARM64Entry.run ARM64Entry.image origin 22 input=some out) :
    run origin slots input=some (returned origin out 0) := by
  rw [show 22=11+11 from rfl,ARM64Entry.run_add,opened] at complete
  simp only [Option.bind_some] at complete
  simp [run,opened,whereAt,complete]

private abbrev Worker := Code → Memory → Registers → Option (Registers × Memory)

private theorem probed_run {origin slots input mid out} (worker : Worker) (k : Nat)
    (summary : ∀ {m r x after}, worker ARM64Probe.image m r=some (x,after) →
      Segment ARM64Probe.image (0,r,m) (94,x,after) 45 1)
    (opened : ARM64Entry.run ARM64Entry.image origin 11 input=some mid) (whereAt : mid.pc=60)
    (enough : k<slots) (complete : ARM64Exhaust.returningVia worker origin k input=some out) :
    run origin slots input=some (returned ((origin+60)+BitVec.ofNat 64 ARM64Hit.tailOffset) out (k+1)) := by
  simp only [ARM64Exhaust.returningVia,opened,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff] at complete
  obtain ⟨start,setup,r,skips,⟨endRegs,m⟩,done,tail⟩ := complete
  have seg := (ARM64Run.misses_segment skips).trans (summary done)
  have engine := seg.finish (gas:=45*slots) (by omega)
  simp only [run,opened,whereAt,Option.bind_eq_bind,Option.bind_some]
  simp [guard,setup,engine,tail]
  simp [ARM64Entry.keyState,whereAt]

private def hitWorker (code : Code) (m : Memory) (r : Registers) := do
  return (← ARM64Hit.matchedPath code m r,m)
private theorem hit_summary {m r x after} (ok : hitWorker ARM64Probe.image m r=some (x,after)) :
    Segment ARM64Probe.image (0,r,m) (94,x,after) 45 1 := by
  simp only [hitWorker,Option.bind_eq_bind,Option.pure_def,Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨t,path,eq,frame⟩ := ok
  subst t; subst after; exact (ARM64Run.hit_segment path).weaken (by decide)

private theorem hit_via {origin k input} :
    ARM64Entry.returningHit origin k input = ARM64Exhaust.returningVia hitWorker origin k input := by
  simp [ARM64Entry.returningHit,ARM64Miss.homeReturning,ARM64Hit.returning,ARM64Exhaust.returningVia,
    hitWorker,Option.bind_assoc]

/-- For every pair of incoming edges, the one executable dispatcher returns
the extracted Oak edge and writes an arena representing the extracted result.
The caller recovers X19–X30, SP and the return address. The extra Oak fuel
is arbitrary. Both the uniform sufficient fuel and the bound on actual bucket
reads depend only on the allocated mask. -/
theorem total {cap terms variants : UInt32} {allocFuel : Nat} {l old a m b r}
    (admit : Oak.CNFEmission.bdd_allocation_fits cap terms variants allocFuel=some true)
    (built : Oak.CNFEmission.layout_for cap terms allocFuel=some l) (rel : BDDUnique.State l old a)
    (p : ARM64Entry.Inputs l a m b r) (fields : ARM64Exhaust.Fields l m b r)
    (separate : (r 0#5).toNat+56≤(r 1#5).toNat ∨ (r 1#5).toNat+a.size*4≤(r 0#5).toNat)
    (origin : BitVec 64) (aligned : b%16=0) (room : b+80<2^64) (fuel : Nat) :
    ∃ out edge arena, run origin (l.umask.toNat+1) ⟨r,b+80,m,0⟩=some out ∧
      Oak.CNFEmission.mk l a (read r 3#5) (read r 4#5) (read r 5#5) (fuel+2+l.umask.toNat)=some (edge,arena) ∧
      out.buckets≤l.umask.toNat+1 ∧ out.regs 0#5=edge.toBitVec.zeroExtend 64 ∧
      out.sp=b+80 ∧ out.target=r 30#5 ∧ (∀ q : BitVec 5, 19≤q.toNat → q.toNat≤30 → out.regs q=r q) ∧
      Represents out.mem (r 1#5).toNat arena := by
  have opened := ARM64Entry.entry_branch origin m b r aligned room
  have space : l.total.toNat≤a.size := rel.sameSize ▸ rel.space
  by_cases equal : read r 4#5=read r 5#5
  · rw [if_pos equal] at opened
    obtain ⟨⟨out,finish,result,sp,ret,regs,_,_,represented⟩,src⟩ :=
      ARM64Entry.equal_return origin m b r l a (fuel+2+l.umask.toNat) aligned room equal
    exact ⟨_,_,_,equal_run opened rfl finish,src,Nat.zero_le _,result,sp,ret,regs,
      represented _ _ p.represented p.spanApart⟩
  rw [if_neg equal] at opened
  let q := ARM64Entry.keyState origin ⟨r,b+80,m,0⟩
  obtain ⟨k,last,bound,path,lastCase⟩ :=
    ProbeBound.allocation_path admit built rel (read r 3#5) (ARM64Key.low q) (ARM64Key.high q)
  let extra := fuel+(l.umask.toNat-k)
  have sameFuel : extra+2+k=fuel+2+l.umask.toNat := by dsimp [extra]; omega
  have enough : k<l.umask.toNat+1 := by omega
  rcases lastCase with empty | hit
  · by_cases full : l.cap≤count l a
    · obtain ⟨⟨out,finish,result,sp,ret,regs,_,represented,_⟩,src⟩ :=
        ARM64Exhaust.abi_exhaust origin p fields rel.geo space aligned room equal path empty full extra
      have actual := probed_run ARM64Exhaust.visit k
        (fun h => (ARM64Run.exhaust_segment h).weaken (by decide)) opened rfl enough finish
      exact ⟨_,_,_,actual,sameFuel ▸ src,enough,result,sp,ret,regs,represented⟩
    · obtain ⟨⟨out,finish,result,sp,ret,regs,_,represented,_⟩,src⟩ :=
        ARM64Insert.abi_insert origin p fields rel.geo space separate aligned room equal path empty
          (UInt32.not_le.mp full) extra
      have actual := probed_run ARM64Insert.visit k ARM64Run.insert_segment opened rfl enough finish
      exact ⟨_,_,_,actual,sameFuel ▸ src,enough,result,sp,ret,regs,represented⟩
  · obtain ⟨⟨out,finish,result,sp,ret,_,represented,reloaded⟩,src⟩ :=
      ARM64Entry.unequal_return origin p rel.geo space aligned room equal path hit extra
    have regs := ARM64Exhaust.restored_registers (out:=out.regs) (r:=r)
      (fun i valid => (reloaded.slots i valid).trans (ARM64Entry.load_saved m b r valid))
      reloaded.x28 reloaded.x29 reloaded.link
    rw [hit_via] at finish
    have actual := probed_run hitWorker k hit_summary opened rfl enough finish
    exact ⟨_,_,_,actual,sameFuel ▸ src,enough,result,sp,ret,regs,represented⟩

/-- A returning extracted call simultaneously returns the same edge in the
unpacked reference table and establishes the interner relation for the next call. -/
theorem reference_result {l old a v lo hi fuel edge arena} (rel : BDDUnique.State l old a)
    (source : Oak.CNFEmission.mk l a v lo hi fuel=some (edge,arena)) :
    ∃ next, Reference.mk l old v lo hi fuel=some (edge,next) ∧ BDDUnique.State l next arena := by
  have agree := BDDUnique.intern rel v lo hi fuel
  rw [source] at agree
  cases h : Reference.mk l old v lo hi fuel with
  | none => rw [h] at agree; contradiction
  | some pair =>
    obtain ⟨x,next⟩ := pair
    rw [h] at agree
    obtain ⟨rfl,state⟩ := agree
    exact ⟨next,rfl,state⟩

end Oak.BDDUnique.ARM64Total
