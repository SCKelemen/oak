/-! The two SAT watch-replacement policies inspect the same candidates.
The cursor starts inside the unwatched suffix. Every complete circuit
ends after the prefix preceding the cursor. -/
namespace Oak.WatchSelection

def scanOrder (circular : Bool) (cursor : Nat) (suffix : List α) : List α :=
  if circular then suffix.drop cursor ++ suffix.take cursor else suffix

theorem covers (policy : Bool) (cursor : Nat) (suffix : List α) (x : α) :
    x ∈ scanOrder policy cursor suffix ↔ x ∈ suffix := by
  cases policy
  · simp [scanOrder]
  · simp only [scanOrder, if_true, List.mem_append]
    rw [or_comm]
    rw [← List.mem_append, List.take_append_drop]

/-- Giving up the search for a replacement is justified exactly when
every remaining literal fails the acceptance predicate. -/
theorem no_replacement (policy : Bool) (cursor : Nat) (suffix : List α)
    (accepts : α → Bool) :
    (scanOrder policy cursor suffix).find? accepts = none ↔
      ∀ x ∈ suffix, accepts x = false := by
  simp [List.find?_eq_none, covers]

end Oak.WatchSelection
