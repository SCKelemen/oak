import Oak.BDDUniqueARM64Run

/-! Relate the existing checked path steppers to execution at successive
decoded PCs. The bounds count transitions; the second number counts actual
loads of the probed table bucket, excluding node data and descriptors. -/
set_option autoImplicit false
namespace Oak.BDDUnique.ARM64Run
open Oak.AArch64BitwiseFunction (Registers)
open Oak.AArch64SpillMemory (Memory)

private theorem header {code m r rd} (ok : ARM64Probe.header code m r=some rd) :
    Segment code (0,r,m) (8,rd,m) 6 1 :=
  block_segment (by decide : 94∉ARM64Probe.headerPCs) ok

private theorem compare {code m p s t} (atField : p=66 ∨ p=73 ∨ p=80)
    (ok : ARM64Miss.compareAt code m p s=some t) :
    Segment code (s.1,s.2,m) (t.1,t.2,m) 5 0 := by
  obtain ⟨pc,r⟩ := s; obtain ⟨target,out⟩ := t
  by_cases skip : pc=90
  · subst pc; change some (90,r)=some (target,out) at ok
    obtain ⟨eq,reg⟩ := Prod.mk.inj (Option.some.inj ok); subst target; subst out
    exact (Segment.refl _ _).weaken (by decide)
  · by_cases field : pc=p
    · subst pc; simp [ARM64Miss.compareAt,skip,guard] at ok
      rcases atField with eq|eq|eq <;> subst p
      all_goals exact walk_segment (by decide) ok
    · simp [ARM64Miss.compareAt,skip,guard,field,Alternative.failure] at ok

theorem miss_segment {code m r out} (ok : ARM64Miss.round code m r=some out) :
    Segment code (0,r,m) (0,out,m) 30 1 := by
  simp only [ARM64Miss.round,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨rd,a,⟨pc0,r0⟩,b,s1,c,s2,d,⟨pc3,r3⟩,e,final⟩ := ok
  by_cases eq : pc3=90
  · subst pc3; simp [ARM64Miss.advance,guard] at final
    have first := header a
    have dispatch : Segment code (8,rd,m) (pc0,r0,m) 5 0 :=
      walk_segment (by decide : 94∉ARM64Hit.occupiedPCs) b
    have back : Segment code (90,r3,m) (0,out,m) 4 0 :=
      block_segment (by decide : 94∉ARM64Miss.nextPCs) final
    exact (((((first.trans dispatch).trans (compare (.inl rfl) c)).trans
      (compare (.inr (.inl rfl)) d)).trans (compare (.inr (.inr rfl)) e)).trans back)
  · simp [ARM64Miss.advance,guard,eq,Alternative.failure] at final

theorem misses_segment {code m r out k} (ok : ARM64Miss.rounds code m k r=some out) :
    Segment code (0,r,m) (0,out,m) (30*k) k := by
  induction k generalizing r with
  | zero => have eq : r=out := Option.some.inj ok; subst out; exact Segment.refl _ _
  | succ k ih =>
    obtain ⟨mid,fst,rest⟩ := Option.bind_eq_some_iff.mp ok
    have walked := (miss_segment fst).trans (ih rest)
    simpa only [Nat.mul_succ,Nat.add_comm 30,Nat.add_comm 1] using walked

theorem hit_segment {code m r out} (ok : ARM64Hit.matchedPath code m r=some out) :
    Segment code (0,r,m) (94,out,m) 32 1 := by
  simp only [ARM64Hit.matchedPath,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨rd,a,r0,b,r1,c,r2,d,r3,e,f⟩ := ok
  have b' : Segment code (8,rd,m) (66,r0,m) 5 0 := block_segment (by decide : 94∉ARM64Hit.occupiedPCs) b
  have c' : Segment code (66,r0,m) (73,r1,m) 5 0 := block_segment (by decide : 94∉ARM64Hit.fieldPCs 66) c
  have d' : Segment code (73,r1,m) (80,r2,m) 5 0 := block_segment (by decide : 94∉ARM64Hit.fieldPCs 73) d
  have e' : Segment code (80,r2,m) (87,r3,m) 5 0 := block_segment (by decide : 94∉ARM64Hit.fieldPCs 80) e
  have f' : Segment code (87,r3,m) (94,out,m) 6 0 := block_segment (by decide : 94∉ARM64Hit.leavePCs) f
  exact ((((((header a).trans b').trans c').trans d').trans e').trans f')

theorem exhaust_segment {code m r endRegs after} (ok : ARM64Exhaust.visit code m r=some (endRegs,after)) :
    Segment code (0,r,m) (94,endRegs,after) 25 1 := by
  simp only [ARM64Exhaust.visit,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨rd,a,pre,b,c⟩ := ok
  have b' : Segment code (8,rd,m) (20,pre,m) 9 0 :=
    block_segment (by decide : 94∉ARM64Exhaust.testPCs) b
  have c' : Segment code (20,pre,m) (94,endRegs,after) 10 0 :=
    action_segment (by decide : 94∉ARM64Exhaust.finishPCs) c
  exact ((header a).trans b').trans c'

theorem insert_segment {code m r endRegs after} (ok : ARM64Insert.visit code m r=some (endRegs,after)) :
    Segment code (0,r,m) (94,endRegs,after) 45 1 := by
  simp only [ARM64Insert.visit,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨rd,a,pre,b,⟨r1,m1⟩,c,⟨r2,m2⟩,d,⟨r3,m3⟩,e,⟨r4,m4⟩,f,last⟩ := ok
  have b' : Segment code (8,rd,m) (27,pre,m) 7 0 :=
    block_segment (by decide : 94∉ARM64Insert.testPCs) b
  have c' : Segment code (27,pre,m) (32,r1,m1) 4 0 :=
    action_segment (by decide : 94∉ARM64Insert.colPCs 27) c
  have d' : Segment code (32,r1,m1) (37,r2,m2) 4 0 :=
    action_segment (by decide : 94∉ARM64Insert.colPCs 32) d
  have e' : Segment code (37,r2,m2) (42,r3,m3) 4 0 :=
    action_segment (by decide : 94∉ARM64Insert.colPCs 37) e
  have f' : Segment code (42,r3,m3) (52,r4,m4) 9 0 :=
    action_segment (by decide : 94∉ARM64Insert.bucketPCs) f
  have g' : Segment code (52,r4,m4) (94,endRegs,after) 11 0 :=
    action_segment (by decide : 94∉ARM64Insert.countPCs) last
  exact (((((((header a).trans b').trans c').trans d').trans e').trans f').trans g')

end Oak.BDDUnique.ARM64Run
