import Oak.BoundedScalarLaws

/-! Composition for the actual four-node bounded lattice program. The
decoder for the truth value and the normal form use the same child index
selection, including the default for forward or otherwise invalid children. -/
set_option autoImplicit false
namespace Oak.BoundedFormulaLaws
open BoundedLawsExtracted

private def pick {α : Type} (z : α) (i limit : UInt8) (a b c : α) :=
  if i≥limit then z else if i=0 then a else if i=1 then b else c

private def four {α : Type} (f : Formula) (z : α) (step : UInt8 → UInt8 → α → α → α) : α :=
  let op (i : Nat) := f.op.getD i 0
  let left (i : Nat) := f.arg.getD i 0 &&& 3
  let right (i : Nat) := (f.arg.getD i 0 >>> (2:UInt8)) &&& 3
  let next (i : Nat) (a b c : α) := step (op i) (left i)
    (pick z (left i) i.toUInt8 a b c) (pick z (right i) i.toUInt8 a b c)
  let a := step (op 0) (left 0) z z
  let b := next 1 a z z
  let c := next 2 a b z
  next 3 a b c

private theorem map_pick {α β : Type} (h : α → β) (z : α) (i bound : UInt8) (a b c : α) :
    h (pick z i bound a b c) = pick (h z) i bound (h a) (h b) (h c) := by
  unfold pick
  split
  · rfl
  split
  · rfl
  split <;> rfl

private theorem map_four {α β : Type} (f : Formula) (h : α → β) (z : α)
    (step : UInt8 → UInt8 → α → α → α) (step' : UInt8 → UInt8 → β → β → β)
    (commute : ∀ op i a b, h (step op i a b)=step' op i (h a) (h b)) :
    h (four f z step) = four f (h z) step' := by
  simp only [four,commute,map_pick h]

private def atomIndex (i : UInt8) : UInt8 := if i &&& 3=3 then 2 else i &&& 3
private def atomMask (i : UInt8) : UInt8 := ((1:UInt32) <<< ((1:UInt32) <<< (atomIndex i).toUInt32)).toUInt8
private def atomValue (i v : UInt8) := (((1:UInt8) <<< atomIndex i) &&& ~~~v)==0

private def valueNode (v op i : UInt8) (a b : Bool) : Bool :=
  if op=0 then false else if op=1 then true else if op=2 then atomValue i v
  else if op=3 then a || b else if op=4 then a && b else false
private def normalNode (product : UInt8 → UInt8 → UInt8) (op i a b : UInt8) : UInt8 :=
  if op=0 then 0 else if op=1 then 1 else if op=2 then atomMask i
  else if op=3 then a ||| b else if op=4 then product a b else 0

private theorem merge {α : Type} (p : Prop) [Decidable p] (x y : α) :
    (if p then some x else some y)=some (if p then x else y) := by split <;> rfl

private theorem valueNode_run (op i v : UInt8) (a b : Bool) (k : Nat) :
    node_denote op i a b v k=some (valueNode v op i a b) := by
  simp [node_denote,clause_holds,atom_index,valueNode,atomValue,atomIndex,
    bind,pure,Option.bind,merge]

private theorem normalNode_run {product : UInt8 → UInt8 → UInt8} {k : Nat}
    (prod : ∀ x y, dnf_product x y k=some (product x y)) (op i a b : UInt8) :
    node_dnf op i a b k=some (normalNode product op i a b) := by
  simp [node_dnf,dnf_never,dnf_any,dnf_atom,atom_index,dnf_union,prod,normalNode,atomMask,atomIndex,
    bind,pure,Option.bind,merge]

private theorem denote_run (f : Formula) (v : UInt8) (k : Nat) :
    denote f v k=some (four f false (valueNode v)) := by
  simp [denote,pick_denote,node_l,node_r,valueNode_run,four,pick,bind,pure,Option.bind]

private theorem normal_run {product : UInt8 → UInt8 → UInt8} {k : Nat}
    (prod : ∀ x y, dnf_product x y k=some (product x y)) (f : Formula) :
    dnf_of f k=some (four f 0 (normalNode product)) := by
  simp [dnf_of,pick_dnf,dnf_never,node_l,node_r,normalNode_run prod,four,pick,bind,pure,Option.bind,merge]

private theorem four_denotes (holds : UInt8 → UInt8 → Bool) (prod : UInt8 → UInt8 → UInt8)
    (bottom : ∀ v, holds 0 v=false) (top : ∀ v, holds 1 v=true)
    (atom : ∀ i v, holds (atomMask i) v=atomValue i v)
    (join : ∀ a b v, holds (a ||| b) v=(holds a v || holds b v))
    (meet : ∀ a b v, holds (prod a b) v=(holds a v && holds b v)) (f : Formula) (v : UInt8) :
    holds (four f 0 (normalNode prod)) v = four f false (valueNode v) := by
  have node (op i a b : UInt8) :
      holds (normalNode prod op i a b) v = valueNode v op i (holds a v) (holds b v) := by
    unfold normalNode valueNode
    split
    · apply bottom
    split
    · apply top
    split
    · apply atom
    split
    · apply join
    split
    · apply meet
    · apply bottom
  simpa only [bottom] using map_four f (fun d => holds d v) 0 (normalNode prod) (valueNode v) node

private theorem leaf_words (v : UInt8) :
    dnf_holds 0 v 9=some false ∧ dnf_holds 1 v 9=some true ∧
    dnf_holds 2 v 9=some (((1:UInt8) &&& ~~~v)==0) ∧
    dnf_holds 4 v 9=some (((2:UInt8) &&& ~~~v)==0) ∧
    dnf_holds 16 v 9=some (((4:UInt8) &&& ~~~v)==0) := by
  obtain ⟨bits⟩ := v
  revert bits
  decide +kernel

private theorem atomic (holds : UInt8 → UInt8 → Bool)
    (run : ∀ d v, dnf_holds d v 9=some (holds d v)) (i v : UInt8) :
    holds (atomMask i) v=atomValue i v := by
  have indexes (a : UInt8) : atomIndex a=0 ∨ atomIndex a=1 ∨ atomIndex a=2 := by
    obtain ⟨bits⟩ := a
    revert bits
    decide +kernel
  obtain ⟨_,_,a,b,c⟩ := leaf_words v
  rw [run] at a b c
  rcases indexes i with e|e|e <;> simp only [atomMask,atomValue,e] <;> first
    | exact Option.some.inj a | exact Option.some.inj b | exact Option.some.inj c

private theorem denotes (f : Formula) (v : UInt8) (fuel : Nat) :
    denote f v (fuel+9)=some (BoundedScalarLaws.holds (four f 0 (normalNode BoundedScalarLaws.product)) v) := by
  have bottom (w : UInt8) := Option.some.inj ((BoundedScalarLaws.holdsRun 0 w 0).symm.trans (leaf_words w).1)
  have top (w : UInt8) := Option.some.inj ((BoundedScalarLaws.holdsRun 1 w 0).symm.trans (leaf_words w).2.1)
  rw [denote_run, four_denotes BoundedScalarLaws.holds BoundedScalarLaws.product bottom top
    (atomic BoundedScalarLaws.holds (fun d v => BoundedScalarLaws.holdsRun d v 0))
    BoundedScalarLaws.holdsUnion BoundedScalarLaws.holdsProduct]

-- Keep the denotation abstract while simplifying the extracted call graph.
-- This avoids reducing individual nodes during the final equality check.
private theorem normalize_claim {holds : UInt8 → UInt8 → Bool} {prod : UInt8 → UInt8 → UInt8} {k : Nat}
    (values : ∀ d v, dnf_holds d v k=some (holds d v)) (products : ∀ a b, dnf_product a b k=some (prod a b))
    (semantic : ∀ f v, denote f v k=some (holds (four f 0 (normalNode prod)) v)) (f : Formula) (v : UInt8) :
    BoundedLawsExtracted.dnf_of_denotes f v k=some true := by
  simp [BoundedLawsExtracted.dnf_of_denotes,normal_run products,values,semantic,bind,pure,Option.bind]

private theorem sound_claim {holds : UInt8 → UInt8 → Bool} {prod : UInt8 → UInt8 → UInt8} {k : Nat}
    (values : ∀ d v, dnf_holds d v k=some (holds d v)) (products : ∀ a b, dnf_product a b k=some (prod a b))
    (semantic : ∀ f v, denote f v k=some (holds (four f 0 (normalNode prod)) v))
    (sound : ∀ a b v, decide_sound a b v k=some true) (f g : Formula) (v : UInt8) :
    BoundedLawsExtracted.is_subtype_sound f g v k=some true := by
  have law := sound (four f 0 (normalNode prod)) (four g 0 (normalNode prod)) v
  simpa [BoundedLawsExtracted.is_subtype_sound,is_subtype,normal_run products,decide_sound,semantic,values,
    Option.bind_eq_bind,Option.bind_some,Option.pure_def] using law

private theorem complete_claim {holds : UInt8 → UInt8 → Bool} {prod : UInt8 → UInt8 → UInt8} {k : Nat}
    (values : ∀ d v, dnf_holds d v k=some (holds d v)) (products : ∀ a b, dnf_product a b k=some (prod a b))
    (semantic : ∀ f v, denote f v k=some (holds (four f 0 (normalNode prod)) v))
    (complete : ∀ a b, decide_complete a b k=some true) (f g : Formula) :
    BoundedLawsExtracted.is_subtype_complete f g k=some true := by
  have law := complete (four f 0 (normalNode prod)) (four g 0 (normalNode prod))
  simpa [BoundedLawsExtracted.is_subtype_complete,is_subtype,normal_run products,decide_complete,semantic,values,
    Option.bind_eq_bind,Option.bind_some,Option.pure_def] using law

open BoundedScalarLaws (holdsRun productRun)

/-- Every four-node source formula evaluates to its normal form's truth value
at every valuation, including arbitrary forward references and opcodes. -/
theorem dnf_of_denotes (f : Formula) (v : UInt8) (fuel : Nat) :
    BoundedLawsExtracted.dnf_of_denotes f v (fuel+9)=some true :=
  normalize_claim (fun a w => holdsRun a w fuel) (fun a b => productRun a b fuel)
    (fun f w => denotes f w fuel) f v

/-- An accepted subtype pair implies pointwise containment of the two source formulas. -/
theorem is_subtype_sound (f g : Formula) (v : UInt8) (fuel : Nat) :
    BoundedLawsExtracted.is_subtype_sound f g v (fuel+9)=some true :=
  sound_claim (fun a w => holdsRun a w fuel) (fun a b => productRun a b fuel)
    (fun f w => denotes f w fuel) (fun a b w => BoundedScalarLaws.decide_sound a b w fuel) f g v

/-- A rejected pair's actual countermodel satisfies the left formula and falsifies the right. -/
theorem is_subtype_complete (f g : Formula) (fuel : Nat) :
    BoundedLawsExtracted.is_subtype_complete f g (fuel+9)=some true :=
  complete_claim (fun a w => holdsRun a w fuel) (fun a b => productRun a b fuel)
    (fun f w => denotes f w fuel) (fun a b => BoundedScalarLaws.decide_complete a b fuel) f g

end Oak.BoundedFormulaLaws
