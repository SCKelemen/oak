import Oak.SolverLaws

/-! The elimination stack is written by variable, positive parents then negative
parents. Reconstruction walks both the groups and the entries backward. -/
namespace Oak.SolverLaws

open Oak.RupCheck

namespace Elimination

/-- Live parent clauses in the order the solver encounters their occurrence lists. -/
structure Group where
  pivot : Nat
  positive : List Clause
  negative : List Clause

def tagged (x : Nat) (polarity : Bool) (cs : List Clause) : Stack :=
  cs.map fun c => (c, ⟨x, polarity⟩)

def positiveEntries (g : Group) : Stack := tagged g.pivot true g.positive

def fullEntries (g : Group) : Stack :=
  positiveEntries g ++ tagged g.pivot false g.negative

private theorem reconstruct_append (a : Assignment) (s t : Stack) :
    reconstruct a (s ++ t) = reconstruct (reconstruct a s) t := by
  induction s generalizing a with
  | nil => rfl
  | cons e s ih =>
    rcases e with ⟨c, p⟩
    simp only [List.cons_append, reconstruct]
    apply ih

/-- A negative pivot cannot change a false-initialized variable. This holds
even if reconstruction tests a clause that has no other satisfied literal. -/
private theorem tagged_same (a : Assignment) (x : Nat) (b : Bool) (cs : List Clause) (hx : a x = b) :
    reconstruct a (tagged x b cs) = a := by
  have unchanged : flip a ⟨x,b⟩ = a := by
    funext i; by_cases hi : i=x <;> simp [flip,hi,hx]
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simpa only [tagged,List.map_cons,reconstruct,unchanged,ite_self] using ih

private theorem tagged_other (a : Assignment) (x : Nat) (b : Bool) (cs : List Clause) :
    AgreeOff x a (reconstruct a (tagged x b cs)) := by
  induction cs generalizing a with
  | nil => exact agreeOff_refl _ _
  | cons c cs ih =>
    intro i ne
    simp only [tagged,List.map_cons,reconstruct]
    split
    · exact ih a i ne
    · exact (agreeOff_flip (p := ⟨x,b⟩) (agreeOff_refl x a) rfl i ne).trans (ih _ i ne)

private theorem tagged_reverse (x : Nat) (b : Bool) (cs : List Clause) :
    (tagged x b cs).reverse = tagged x b cs.reverse := by
  simp [tagged,List.map_reverse]

/-- Retaining just the positive parents of one variable returns exactly the
same assignment. The false start is the default in the production model
extension, and the negative group is reached first on the reverse walk. -/
theorem reconstruct_positive_group (g : Group) (a : Assignment) (initial : a g.pivot = false) :
    reconstruct a (fullEntries g).reverse = reconstruct a (positiveEntries g).reverse := by
  rw [fullEntries,List.reverse_append,reconstruct_append,tagged_reverse,tagged_same _ _ _ _ initial]

private theorem groups_in_replay_order (groups : List Group) (a : Assignment)
    (distinct : (groups.map Group.pivot).Nodup)
    (initial : ∀ g ∈ groups, a g.pivot = false) :
    reconstruct a (groups.flatMap fun g => (fullEntries g).reverse) =
      reconstruct a (groups.flatMap fun g => (positiveEntries g).reverse) := by
  induction groups generalizing a with
  | nil => rfl
  | cons g gs ih =>
    have nd := List.nodup_cons.mp distinct
    simp only [List.flatMap_cons,reconstruct_append,reconstruct_positive_group _ _ (initial g List.mem_cons_self)]
    apply ih _ nd.2
    intro k hk
    have hne : k.pivot ≠ g.pivot := by
      intro eq
      exact nd.1 (List.mem_map.mpr ⟨k,hk,eq⟩)
    have frame := tagged_other a g.pivot true g.positive.reverse k.pivot hne
    rw [positiveEntries,tagged_reverse,← frame]
    exact initial k (List.mem_cons_of_mem _ hk)

/-- With distinct eliminated variables initialized false, skipping every
negative parent yields pointwise the same complete assignment for any
sequence of groups in production push order, including dependencies that
cross groups. The clauses and the other variables are arbitrary. -/
theorem reconstruct_positive_stack (groups : List Group) (a : Assignment)
    (distinct : (groups.map Group.pivot).Nodup)
    (initial : ∀ g ∈ groups, a g.pivot = false) :
    reconstruct a (groups.flatMap fullEntries).reverse =
      reconstruct a (groups.flatMap positiveEntries).reverse := by
  rw [List.reverse_flatMap,List.reverse_flatMap]
  apply groups_in_replay_order
  · simpa only [List.map_reverse] using (List.reverse_perm _).symm.nodup distinct
  · simpa using initial

/-- Under the usual resolution hypotheses, the compact walk satisfies all
eliminated parents, including the omitted negative ones, and every
untouched clause. -/
theorem positive_group_models (g : Group) (a : Assignment) (initial : a g.pivot = false) (rest : List Clause)
    (parents : OnVariable g.pivot (fullEntries g).reverse)
    (res : ResolventsHold a (fullEntries g).reverse)
    (avoid : ∀ c ∈ rest, Avoids g.pivot c)
    (hrest : ∀ c ∈ rest, SatisfiesClause a c) :
    (∀ c p, (c,p) ∈ fullEntries g → SatisfiesClause (reconstruct a (positiveEntries g).reverse) c) ∧
      ∀ c ∈ rest, SatisfiesClause (reconstruct a (positiveEntries g).reverse) c := by
  rw [← reconstruct_positive_group g a initial]
  simpa using elimination_step_models (fullEntries g).reverse rest parents res avoid hrest

end Elimination
end Oak.SolverLaws
