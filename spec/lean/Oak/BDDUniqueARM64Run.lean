import Oak.BDDUniqueARM64Insert

/-! Execute the word at the current loop-relative PC until the common
return tail. Each guarded comparison and its conditional branch count as
one transition. Only an executed bucket load at PC 7 counts as a probe. -/
set_option autoImplicit false
namespace Oak.BDDUnique.ARM64Run
open Oak.AArch64BitwiseFunction (Registers)
open Oak.AArch64SpillMemory (Memory)
open ARM64Exhaust (Action decode applyAction)
abbrev Code := Array (BitVec 32)
abbrev Machine := Nat × Registers × Memory
abbrev LoopResult := Nat × Registers × Memory

private def count (k : Nat) (o : Option LoopResult) : Option LoopResult :=
  o.map fun (n,r,m) => (k+n,r,m)
def inspect (pc : Nat) : Nat := if pc=7 then 1 else 0
def loop (code : Code) : Nat → Machine → Option LoopResult
  | 0,(pc,r,m) => if pc=94 then some (0,r,m) else none
  | gas+1,(pc,r,m) => if pc=94 then some (0,r,m) else do
    let op ← decode code pc
    count (inspect pc) (loop code gas (applyAction pc r m op))

private theorem count_zero (o : Option LoopResult) : count 0 o=o := by
  cases o <;> simp [count]
private theorem count_add (i j : Nat) (o : Option LoopResult) : count i (count j o)=count (i+j) o := by
  cases o <;> simp [count,Nat.add_assoc]

/-- At most `budget` decoded transitions pass through exactly `seen` bucket
loads between these states. The continuation runs with arbitrary extra fuel. -/
def Segment (code : Code) (s t : Machine) (budget seen : Nat) : Prop :=
  ∃ k≤budget, ∀ tail, loop code (k+tail) s=count seen (loop code tail t)

theorem Segment.refl (code : Code) (s : Machine) : Segment code s s 0 0 :=
  ⟨0,Nat.le_refl _,fun k => by rw [Nat.zero_add,count_zero]⟩
theorem Segment.trans {code s t u b c i j} (a : Segment code s t b i) (d : Segment code t u c j) :
    Segment code s u (b+c) (i+j) := by
  obtain ⟨k,le,h⟩ := a; obtain ⟨k',le',h'⟩ := d
  exact ⟨k+k',by omega,fun n => by rw [Nat.add_assoc,h,h',count_add]⟩
theorem Segment.weaken {code s t a b n} (run : Segment code s t a n) (le : a≤b) : Segment code s t b n := by
  obtain ⟨k,kb,rest⟩ := run; exact ⟨k,by omega,rest⟩

private theorem next {code pc r m op} (notExit : pc≠94) (d : decode code pc=some op) :
    Segment code (pc,r,m) (applyAction pc r m op) 1 (inspect pc) := by
  refine ⟨1,Nat.le_refl _,fun k => ?_⟩
  rw [Nat.add_comm 1 k,loop,if_neg notExit]
  simp only [d,Option.bind_eq_bind,Option.bind_some]

-- Both existing block steppers decode a finite PC list before following
-- its branches. A successful such execution equals decode-at-fetch.
private theorem stream {α β σ : Type} (dec : α → Option β) (act : σ → α × β → Option σ) (xs : List α) (s : σ) :
    (do let ops ← xs.mapM fun i => (dec i).map fun d => (i,d)
        ops.foldlM act s) =
      xs.foldlM (fun st i => do let d ← dec i; act st (i,d)) s := by
  induction xs generalizing s with
  | nil => rfl
  | cons i rest ih =>
    cases d : dec i with
    | none => simp [List.mapM_cons,List.foldlM_cons,d]
    | some op =>
      cases a : act s (i,op) with
      | none =>
        cases ds : rest.mapM (fun i => (dec i).map fun d => (i,d)) <;>
          simp [List.mapM_cons,List.foldlM_cons,d,ds,a]
      | some mid =>
        have h := ih mid
        cases ds : rest.mapM (fun i => (dec i).map fun d => (i,d)) <;>
          simpa [List.mapM_cons,List.foldlM_cons,d,ds,a] using h


private theorem fold_segment {σ : Type} {code : Code} (embed : σ → Machine) (f : σ → Nat → Option σ)
    (xs : List Nat) (s t : σ) (ok : xs.foldlM f s=some t)
    (one : ∀ i∈xs, ∀ s t, f s i=some t → Segment code (embed s) (embed t) 1 (inspect i)) :
    Segment code (embed s) (embed t) xs.length (xs.count 7) := by
  induction xs generalizing s with
  | nil => have eq : s=t := Option.some.inj ok; subst t; exact Segment.refl code _
  | cons i rest ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨mid,head,tail⟩ := Option.bind_eq_some_iff.mp ok
    have first := one i (.head _) s mid head
    have next := ih mid tail (fun j hj => one j (.tail _ hj))
    have bound : 1+rest.length=(i::rest).length := by simp [Nat.add_comm]
    have seen : inspect i + rest.count 7=(i::rest).count 7 := by
      by_cases eq : i=7 <;> simp [inspect,eq,Nat.add_comm]
    exact bound ▸ seen ▸ first.trans next

theorem action_segment {code pcs start stop m r out after}
    (valid : 94∉pcs) (ok : ARM64Exhaust.actionBlock code pcs start stop m r=some (out,after)) :
    Segment code (start,r,m) (stop,out,after) pcs.length (pcs.count 7) := by
  unfold ARM64Exhaust.actionBlock ARM64Exhaust.actions at ok
  obtain ⟨ops,ds,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨pc,r',m'⟩,fold,done⟩ := Option.bind_eq_some_iff.mp rest
  by_cases eq : pc=stop
  · subst pc; simp [guard] at done
    obtain ⟨hr,hm⟩ := done; subst r'; subst m'
    let act : Machine → Nat × Action → Option Machine := fun (s : Machine) (atOp : Nat × Action) => do
      guard (s.1=atOp.1); pure (applyAction s.1 s.2.1 s.2.2 atOp.2)
    have old : (do let ops ← pcs.mapM fun i => (decode code i).map fun d => (i,d)
                   ops.foldlM act (start,r,m)) = some (stop,out,after) := by
      simp only [ds,Option.bind_eq_bind,Option.bind_some]; exact fold
    rw [stream] at old
    apply fold_segment id _ pcs _ _ old
    intro i hi ⟨pc,rr,mm⟩ t accepted
    obtain ⟨d,enc,ran⟩ := Option.bind_eq_some_iff.mp accepted
    by_cases atI : pc=i
    · subst pc; simp [act,guard] at ran; subst t
      exact next (fun eq => valid (eq ▸ hi)) enc
    · simp [act,guard,atI,Alternative.failure] at ran
  · simp [guard,eq,Alternative.failure] at done

theorem walk_segment {code pcs start stop m r out} (valid : 94∉pcs)
    (ok : ARM64Probe.walk code m pcs start r=some (stop,out)) :
    Segment code (start,r,m) (stop,out,m) pcs.length (pcs.count 7) := by
  let act : Nat × Registers → Nat × ARM64Probe.Op → Option (Nat × Registers) := fun (s : Nat × Registers) (atOp : Nat × ARM64Probe.Op) => do
    guard (s.1=atOp.1); pure (ARM64Probe.step m s.1 s.2 atOp.2)
  change (do let ops ← pcs.mapM fun i => (ARM64Probe.decodeAt code i).map fun d => (i,d)
             ops.foldlM act (start,r)) = some (stop,out) at ok
  rw [stream] at ok
  apply fold_segment (fun (s : Nat × Registers) => (s.1,s.2,m)) _ pcs _ _ ok
  intro i hi ⟨pc,rr⟩ t accepted
  obtain ⟨d,enc,ran⟩ := Option.bind_eq_some_iff.mp accepted
  by_cases atI : pc=i
  · subst pc; simp [act,guard] at ran; subst t
    have found : decode code i=some (.probe d) := by
      cases fetch : code[i]? with
      | none => simp only [ARM64Probe.decodeAt,fetch,Option.bind_eq_bind,Option.bind_none,reduceCtorEq] at enc
      | some w => simp only [decode,fetch,Option.bind_eq_bind,Option.bind_some,enc,Option.pure_def]
    have tr := next (m:=m) (r:=rr) (fun eq => valid (eq ▸ hi)) found
    cases moved : ARM64Probe.step m i rr d
    simpa only [applyAction,moved] using tr
  · simp [act,guard,atI,Alternative.failure] at ran

theorem block_segment {code pcs start stop m r out} (valid : 94∉pcs)
    (ok : ARM64Probe.block code m pcs start stop r=some out) :
    Segment code (start,r,m) (stop,out,m) pcs.length (pcs.count 7) := by
  unfold ARM64Probe.block at ok
  obtain ⟨⟨pc,t⟩,run,result⟩ := Option.bind_eq_some_iff.mp ok
  by_cases eq : pc=stop
  · subst pc; simp [guard] at result; subst t; exact walk_segment valid run
  · simp [guard,eq,Alternative.failure] at result

theorem Segment.finish {code s r m budget seen gas} (seg : Segment code s (94,r,m) budget seen)
    (enough : budget≤gas) : loop code gas s=some (seen,r,m) := by
  obtain ⟨k,le,h⟩ := seg
  rw [show gas=k+(gas-k) by omega,h]
  cases gas-k <;> simp [loop,count]

end Oak.BDDUnique.ARM64Run
