import Oak.SolverAllocation

set_option autoImplicit false
namespace Oak.BDDBinaryFrames
open Oak.CNFEmission

/-! A binary high descent edits the current frame and the first four words of its child.
A named writable slice in the checked extraction publishes the window back to its
parent array after each store. Relate those writes to individual arena updates. -/

private theorem update {m : Array UInt32} {lo n k : Nat} (v : UInt32)
    (fits : lo+n ≤ m.size) (within : k < n) :
    (m.extract lo (lo+n)).setIfInBounds k v =
      (m.setIfInBounds (lo+k) v).extract lo (lo+n) := by
  have kw : k < (m.extract lo (lo+n)).size := by simp [Nat.min_eq_left fits]; omega
  rw [Array.setIfInBounds_def, dif_pos kw, Array.setIfInBounds_def, dif_pos (by omega)]
  exact Array.set_extract kw

private theorem publish {m : Array UInt32} {lo n k : Nat} (v : UInt32)
    (fits : lo+n ≤ m.size) (within : k < n) :
    m.extract 0 lo ++ (m.setIfInBounds (lo+k) v).extract lo (lo+n) ++
      m.extract (lo+n) m.size = m.setIfInBounds (lo+k) v := by
  rw [←update v fits within]
  have sp : (m.extract 0 lo).size = lo := by simp; omega
  have sw : (m.extract lo (lo+n)).size = n := by simp; omega
  have whole : m.extract 0 lo ++ m.extract lo (lo+n) ++ m.extract (lo+n) m.size = m := by
    simp only [Array.extract_append_extract, Nat.zero_min, Nat.max_eq_right (by omega : lo ≤ lo+n),
      Nat.max_eq_right fits,Array.extract_size]
  calc
    _ = ((m.extract 0 lo ++ m.extract lo (lo+n)) ++ m.extract (lo+n) m.size).setIfInBounds (lo+k) v := by
      rw [Array.setIfInBounds_append_left (by simp;omega),
        Array.setIfInBounds_append_right (by omega : (m.extract 0 lo).size ≤ lo+k),sp]
      simp
    _ = _ := by rw [whole]

private theorem window_size {m : Array UInt32} {lo n : Nat} (valid : lo+n ≤ m.size) :
    (m.extract lo (lo+n)).size = n := by simp; omega

private def writeWindow (lo k : Nat) (v : UInt32) (s : Array UInt32 × Array UInt32) :=
  let w := s.1.setIfInBounds k v
  (w, s.2.extract 0 lo ++ w ++ s.2.extract (lo+w.size) s.2.size)

private theorem write_exact {m : Array UInt32} {lo n k : Nat} (v : UInt32)
    (fits : lo+n ≤ m.size) (inside : k<n) :
    writeWindow lo k v (m.extract lo (lo+n),m) =
      let m' := m.setIfInBounds (lo+k) v
      (m'.extract lo (lo+n),m') := by
  simp only [writeWindow,update v fits inside]
  rw [window_size (m:=m.setIfInBounds (lo+k) v) (by simpa using fits),publish v fits inside]

private def steps (lo : Nat) (s : Array UInt32 × Array UInt32) : List (Nat × UInt32) → Array UInt32 × Array UInt32
  | [] => s
  | (k,v)::vs => steps lo (writeWindow lo k v s) vs

/-- Scalar writes, in program order. Offsets are measured from the parent frame. -/
def store (lo : Nat) (m : Array UInt32) : List (Nat × UInt32) → Array UInt32
  | [] => m
  | (k,v)::vs => store lo (m.setIfInBounds (lo+k) v) vs

private theorem steps_exact {m : Array UInt32} {lo n : Nat} (vs : List (Nat × UInt32))
    (fits : lo+n ≤ m.size) (inside : ∀ p ∈ vs, p.1<n) :
    steps lo (m.extract lo (lo+n),m) vs =
      let m' := store lo m vs
      (m'.extract lo (lo+n),m') := by
  induction vs generalizing m with
  | nil => rfl
  | cons p vs ih =>
    rcases p with ⟨k,v⟩
    rw [steps,write_exact (k:=k) v fits (inside (k,v) (by simp)),store]
    exact ih (by simpa using fits) (by intro p hp; exact inside p (by simp [hp]))

private theorem size_store (lo : Nat) (m : Array UInt32) (vs : List (Nat × UInt32)) :
    (store lo m vs).size = m.size := by
  induction vs generalizing m with
  | nil => rfl
  | cons p vs ih => simp [store,ih]

private theorem read {m : Array UInt32} {lo n k : Nat} (fits : lo+n ≤ m.size) (within : k<n) :
    (m.extract lo (lo+n)).getD k 0 = m.getD (lo+k) 0 := by
  have b : lo+k < m.size := by omega
  simp [Array.getD,b,Array.getElem_extract,Nat.min_eq_left fits,within]

private def header (op x y : UInt32) : List (Nat × UInt32) := [(13,op),(14,x),(15,y),(16,0)]

private theorem highShape (m : Array UInt32) (f op result : UInt32) (fuel : Nat) :
    start_high_child m f op result fuel =
      let lo := (f+3).toNat
      let s := steps lo (m.extract lo (lo+17),m) [(4,result),(0,2)]
      some ((),(steps lo s (header op (s.1.getD 2 0) (s.1.getD 3 0))).2) := by
  simp only [start_high_child,header,steps,writeWindow,FRAME_WORDS,
    UInt32.reduceSub,UInt32.reduceAdd,UInt32.reduceToNat]
  rfl

/-- Saving the low result and phase two precedes reading the high operands.
Only the two parent words and the child's four-word header change. -/
theorem high (m : Array UInt32) (f op result : UInt32) (fuel : Nat)
    (fits : f.toNat+20 ≤ m.size) (word : (f+3).toNat = f.toNat+3) :
    start_high_child m f op result fuel =
      let saved := store f.toNat m [(7,result),(3,2)]
      some ((),store f.toNat saved [(16,op),(17,saved.getD (f.toNat+5) 0),
        (18,saved.getD (f.toNat+6) 0),(19,0)]) := by
  let lo := f.toNat+3
  have room : lo+17 ≤ m.size := by dsimp [lo]; omega
  rw [highShape,word]
  dsimp only
  rw [steps_exact [(4,result),(0,2)] room (by simp)]
  let saved := store lo m [(4,result),(0,2)]
  have still : lo+17 ≤ saved.size := by simpa [saved,size_store] using room
  change some ((),(steps lo (saved.extract lo (lo+17),saved) _).2) = _
  rw [read still (by decide : 2<17),read still (by decide : 3<17)]
  simp only [header]
  rw [steps_exact [(13,op),(14,saved.getD (lo+2) 0),(15,saved.getD (lo+3) 0),(16,0)] still (by simp)]
  simp only [saved,lo,store,Nat.add_zero,Nat.add_assoc,Nat.reduceAdd]

/-- The window, the child-header address used by the scalar push, and every
word-index addition are in range under the production allocation and the two
loop guards. The final available child is included. -/
theorem allocated_range {cap terms variants sp : UInt32} {fuel : Nat} {l : Layout} {m : Array UInt32}
    (admit : bdd_allocation_fits cap terms variants fuel = some true)
    (built : layout_for cap terms fuel = some l) (space : l.total.toNat ≤ m.size)
    (active : 0 < sp) (child : sp < l.stack_cap) :
    let f := l.stack_at + (sp-1)*FRAME_WORDS
    f.toNat+20 ≤ m.size ∧ (l.stack_at+sp*FRAME_WORDS).toNat = f.toNat+16 ∧
      ∀ k : UInt32, k.toNat<20 → (f+k).toNat = f.toNat+k.toNat := by
  obtain ⟨_,_,_,u,pow,budget⟩ := Oak.SolverAllocation.bdd_admitted _ _ _ _ admit
  obtain ⟨cl,run,stack,slots,total⟩ : ∃ cl, layout_for_clauses cap terms 0 fuel=some cl ∧
      cl.stack_at=l.stack_at ∧ cl.stack_cap=l.stack_cap ∧ cl.total=l.total := by
    simp only [layout_for_clauses,built,Bind.bind,Option.bind,Option.pure_def]
    exact ⟨_,rfl,rfl,rfl,UInt32.add_zero _⟩
  have room : Oak.CNFLayout.footprint cap terms 0 u < 4294967296 := by
    unfold Oak.SolverAllocation.bddWords at budget
    unfold Oak.CNFLayout.footprint
    change 3*cap.toNat+5*u.toNat+16*(Oak.CNFLayout.stackSlots cap).toNat+64*terms.toNat+3120+0 < _
    omega
  obtain ⟨_,_,_,_,_,span,after,st,cla,finish,_⟩ := Oak.CNFLayout.complete_regions _ _ _ _ _ cl pow run room
  have slots' := (Oak.CNFLayout.prefix_shape _ _ _ _ _ cl pow run).2.2.2.2.2.2.1
  rw [←slots',stack,slots] at span
  rw [total] at finish
  have limit := l.total.toNat_lt
  have live := UInt32.lt_iff_toNat_lt.mp child
  have pos := UInt32.lt_iff_toNat_lt.mp active
  change 0<sp.toNat at pos
  have pred : (sp-1).toNat=sp.toNat-1 := UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr pos)
  have addr (d : UInt32) (bounded : d.toNat ≤ sp.toNat) :
      (l.stack_at+d*FRAME_WORDS).toNat = l.stack_at.toNat+d.toNat*16 := by
    rw [UInt32.toNat_add,UInt32.toNat_mul]
    change (l.stack_at.toNat+(d.toNat*16)%4294967296)%4294967296 = _
    rw [Nat.mod_eq_of_lt (by omega : d.toNat*16 < 4294967296),Nat.mod_eq_of_lt (by omega)]
  have start := addr (sp-1) (by omega)
  rw [pred] at start
  dsimp only
  refine ⟨by omega,by rw [addr sp (by omega),start]; omega,?_⟩
  intro k hk
  rw [UInt32.toNat_add,Nat.mod_eq_of_lt (by omega)]

/-- The actual high-child routine, under the bounds at its call in bdd_apply. -/
theorem high_allocated {cap terms variants sp : UInt32} {allocFuel : Nat} {l : Layout} {m : Array UInt32}
    (admit : bdd_allocation_fits cap terms variants allocFuel = some true)
    (built : layout_for cap terms allocFuel = some l) (space : l.total.toNat ≤ m.size)
    (active : 0 < sp) (child : sp < l.stack_cap) (op result : UInt32) (fuel : Nat) :
    let f := l.stack_at + (sp-1)*FRAME_WORDS
    let saved := store f.toNat m [(7,result),(3,2)]
    start_high_child m f op result fuel =
      some ((),store f.toNat saved [(16,op),(17,saved.getD (f.toNat+5) 0),
        (18,saved.getD (f.toNat+6) 0),(19,0)]) := by
  obtain ⟨extent,_,words⟩ := allocated_range admit built space active child
  exact high m _ op result fuel extent (words 3 (by decide))

end Oak.BDDBinaryFrames
