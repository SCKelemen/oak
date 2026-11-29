/-! # Identity of named callables

The checker stores a free function under its package-qualified identifier
and a method under its receiver identifier followed by `::` and its label.
Identifiers produced by the scanner and package mangler contain no colon.
The name check records whether each occupied slot is callable. A second
declaration may not occupy that slot if either is a callable.
-/

namespace Oak.CallableNamespace

abbrev Name := List Char

inductive Key
  | free (function : Name)
  | method (owner label : Name)
  deriving DecidableEq, Repr

def Key.encode : Key → Name
  | .free function => function
  | .method owner label => owner ++ ':' :: ':' :: label

def Key.wellFormed : Key → Prop
  | .free function => ':' ∉ function
  | .method owner label => ':' ∉ owner ∧ ':' ∉ label

private theorem qualified_injective {owner other label member : Name}
    (ho : ':' ∉ owner) (hp : ':' ∉ other)
    (he : owner ++ ':' :: ':' :: label = other ++ ':' :: ':' :: member) :
    owner = other ∧ label = member := by
  induction owner generalizing other with
  | nil =>
    cases other with
    | nil => simpa using he
    | cons c rest =>
      have h := (List.cons.inj he).1
      exact False.elim (hp (by simp [← h]))
  | cons c rest ih =>
    cases other with
    | nil =>
      have h := (List.cons.inj he).1
      exact False.elim (ho (by simp [h]))
    | cons d tail =>
      obtain ⟨rfl, h⟩ := List.cons.inj he
      obtain ⟨rfl, rfl⟩ := ih (fun hm => ho (List.mem_cons_of_mem _ hm))
        (fun hm => hp (List.mem_cons_of_mem _ hm)) h
      exact ⟨rfl, rfl⟩

/-- Every well-formed symbol from these two namespaces has one identity.
This also covers unrelated receiver types with the same method label. -/
theorem encode_injective {a b : Key} (ha : a.wellFormed) (hb : b.wellFormed)
    (h : a.encode = b.encode) : a = b := by
  cases a with
  | free f =>
    cases b with
    | free g => exact congrArg Key.free h
    | method p m => exact False.elim (ha (by rw [show f = p ++ ':' :: ':' :: m from h]; simp))
  | method p m =>
    cases b with
    | free f => exact False.elim (hb (by rw [show f = p ++ ':' :: ':' :: m from h.symm]; simp))
    | method q n =>
      obtain ⟨rfl, rfl⟩ := qualified_injective ha.1 hb.1 h
      rfl

structure Decl where
  key : Name
  callable : Bool
  deriving DecidableEq

abbrev Seen := Name → Option Bool

def occupy (seen : Seen) (d : Decl) : Seen :=
  fun name => if name = d.key then some d.callable else seen name

/-- The Go map walk in `checkPackageCallableNames`. Duplicate non-callable
declarations are checked by their own declaration rules. -/
def accepts (seen : Seen) : List Decl → Bool
  | [] => true
  | d :: ds =>
    if (seen d.key).any (fun first => first || d.callable) then false
    else accepts (occupy seen d) ds

def available (seen : Seen) (d : Decl) : Prop :=
  (seen d.key).any (fun first => first || d.callable) = false

def compatible (a b : Decl) : Prop :=
  a.key ≠ b.key ∨ (a.callable = false ∧ b.callable = false)

private theorem available_occupy (seen : Seen) (a b : Decl) (ha : available seen a) :
    available (occupy seen a) b ↔ available seen b ∧ compatible a b := by
  unfold available occupy compatible at *
  by_cases h : b.key = a.key
  · rw [h]
    cases hseen : seen a.key <;> cases a.callable <;> cases b.callable <;> simp_all
  · have h' := Ne.symm h
    simp [h, h']

/-- Acceptance is equivalent to pairwise unambiguous callable names,
including names occupied on entry. -/
theorem accepts_iff (seen : Seen) (ds : List Decl) :
    accepts seen ds = true ↔ (∀ d ∈ ds, available seen d) ∧ ds.Pairwise compatible := by
  induction ds generalizing seen with
  | nil => simp [accepts]
  | cons d ds ih =>
    by_cases hd : available seen d
    · have free : (seen d.key).any (fun first => first || d.callable) = false := hd
      simp only [accepts, free, Bool.false_eq_true, ↓reduceIte, ih, List.pairwise_cons,
        List.forall_mem_cons]
      constructor
      · rintro ⟨h, paired⟩
        exact ⟨⟨hd, fun a ha => ((available_occupy seen d a hd).mp (h a ha)).1⟩,
          fun a ha => ((available_occupy seen d a hd).mp (h a ha)).2, paired⟩
      · rintro ⟨⟨_, h⟩, withHead, paired⟩
        exact ⟨fun a ha => (available_occupy seen d a hd).mpr ⟨h a ha, withHead a ha⟩, paired⟩
    · have used : (seen d.key).any (fun first => first || d.callable) = true := by
        cases h : (seen d.key).any (fun first => first || d.callable) <;> simp_all [available]
      simp [accepts, used, hd]

end Oak.CallableNamespace
