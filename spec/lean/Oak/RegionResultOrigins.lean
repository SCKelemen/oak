import Oak.Escape

namespace Oak.RegionResultOrigins

/-! A region contract on one record parameter permits selecting any of its
eligible input fields. At the call site a descriptor can therefore denote
more than one backing owner, even when the checker stores its live loan
under a single key. Lists model finite sets by membership. -/

inductive Summary where
  | one (owner : Nat)
  | alternatives (loanOwner : Nat) (candidates : List Nat)
  deriving Repr, DecidableEq

def possible : Summary → List Nat
  | .one owner => [owner]
  | .alternatives _ owners => owners

/-- The common case stores only the physical loan's owner. A distinct
key can stand for a group, including a singleton with a different key. -/
def summarize (loanOwner : Nat) : List Nat → Option Summary
  | [] => none
  | first :: rest =>
    if (first :: rest).all (· == loanOwner)
    then some (.one loanOwner)
    else some (.alternatives loanOwner (first :: rest))

def callResult (loanOwner : Nat) (inputs : List Summary) : Option Summary :=
  summarize loanOwner (inputs.flatMap possible)

theorem summarize_exact {owners : List Nat} (h : summarize k owners = some result) :
    o ∈ possible result ↔ o ∈ owners := by
  cases owners with
  | nil => simp [summarize] at h
  | cons first rest =>
    simp only [summarize] at h
    split at h
    next all =>
      cases h
      have each : ∀ x ∈ first :: rest, x = k := by simpa using all
      have firstEq := each first (by simp)
      constructor
      · intro mem
        have eq : o = k := by simpa [possible] using mem
        simp [eq, firstEq]
      · intro mem
        simp [possible, each o mem]
    next => cases h; rfl

/-- A successful call transfer represents exactly the union of its
inputs' candidate sets. The concrete callee can return any one of them. -/
theorem callResult_exact (h : callResult k inputs = some result) :
    o ∈ possible result ↔ ∃ d ∈ inputs, o ∈ possible d := by
  exact (summarize_exact h).trans List.mem_flatMap

/-- Evaluation can follow arbitrary chains of aliases, field copies,
slices and nested calls. At a call only the selected input must have
provided the runtime owner. -/
inductive Flow : Nat → Summary → Prop where
  | input : Flow o (.one o)
  | derive : Flow o input → Flow o input
  | choose : d ∈ inputs → Flow o d → callResult k inputs = some result → Flow o result

theorem flow_covered (h : Flow o result) : o ∈ possible result := by
  induction h with
  | input => simp [possible]
  | derive _ ih => exact ih
  | choose member _ call ih => exact (callResult_exact call).mpr ⟨_, member, ih⟩

def admit (allowed : List Nat) (s : Summary) : Bool :=
  (possible s).all (fun o => decide (o ∈ allowed))

theorem returned_owner_allowed (h : Flow o result) (ok : admit allowed result = true) :
    o ∈ allowed := by
  simp only [admit, List.all_eq_true, decide_eq_true_eq] at ok
  exact ok o (flow_covered h)

theorem return_preserves_live_owners (s : Oak.Escape.State) (depthOf : Nat → Nat)
    (hs : Oak.Escape.WF s) (h : Flow o result) (ok : admit allowed result = true)
    (live : ∀ id ∈ allowed, depthOf id < s.depth) :
    Oak.Escape.WF (Oak.Escape.escape s ⟨depthOf o, s.depth⟩) :=
  Oak.Escape.escape_outer_owner_preserves_wf hs (live o (returned_owner_allowed h ok))

/-- Independent read-only result fields have the same lifetime and may
select the same inputs. Each (field, owner) pair is represented by an
entry for the field and one shared collection of owner protections. -/
def readerPairs (fields owners : List Nat) : List (Nat × Nat) :=
  fields.flatMap fun f => owners.map fun o => (f, o)

theorem shared_readers_exact (fields owners : List Nat) :
    (f, o) ∈ readerPairs fields owners ↔ f ∈ fields ∧ o ∈ owners := by
  simp [readerPairs, List.mem_flatMap, List.mem_map]

theorem reader_pair_count (fields owners : List Nat) :
    (readerPairs fields owners).length = fields.length * owners.length := by
  induction fields with
  | nil => simp [readerPairs]
  | cons h t ih => simpa [readerPairs, Nat.succ_mul, Nat.add_comm] using ih

/-- A parent is suspended while it has a live child edge. The checker
removes edges by the child's private descriptor key. This model keeps
the identity of *other* simultaneous loans through the same parent. -/
def releaseChildren (live : List (Nat × Nat)) : List Nat → List (Nat × Nat)
  | [] => live
  | key :: rest => releaseChildren (live.filter (·.2 != key)) rest

theorem live_after_release (live : List (Nat × Nat)) (keys : List Nat) :
    (p, c) ∈ releaseChildren live keys ↔ (p, c) ∈ live ∧ c ∉ keys := by
  induction keys generalizing live with
  | nil => simp [releaseChildren]
  | cons key rest ih =>
    simp [releaseChildren, ih, List.mem_filter, and_assoc]

/-- Once each backing loan is associated with its visible descriptor,
releasing the descriptor restores precisely the parents for which every
live child belonged to that group. -/
theorem parent_available_after_release (live : List (Nat × Nat)) (keys : List Nat) :
    (∀ c, (p, c) ∉ releaseChildren live keys) ↔
    (∀ c, (p, c) ∈ live → c ∈ keys) := by
  constructor
  · intro free c mem
    by_cases h : c ∈ keys
    · exact h
    · exact False.elim (free c ((live_after_release live keys).mpr ⟨mem, h⟩))
  · intro all c mem
    obtain ⟨edge, outside⟩ := (live_after_release live keys).mp mem
    exact outside (all c edge)

end Oak.RegionResultOrigins
