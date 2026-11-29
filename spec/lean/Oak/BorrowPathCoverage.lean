namespace Oak.BorrowPathCoverage

/-- Finite storage shapes after selecting the fields of a record or sum.
Opaque containers can cross the region boundary only when their contents are owned. -/
inductive Shape where
  | owned
  | descriptor (writable : Bool)
  | parameter (slot : Nat)
  | field (name : String) (inner : Shape)
  | both (left right : Shape)
  | container (inner : Shape)
  deriving Repr

abbrev Entry := List String × Bool

def under (name : String) (e : Entry) : Entry := (name :: e.1, e.2)

def paths (env : Nat → Option (List Entry)) : Shape → Option (List Entry)
  | .owned => some []
  | .descriptor w => some [([], w)]
  | .parameter i => env i
  | .field name x => (paths env x).map (List.map (under name))
  | .both x y => do return (← paths env x) ++ (← paths env y)
  | .container x => if paths env x == some [] then some [] else none

/-- Declarative storage membership, independent of the enumerator. An
opaque container still contains any descriptors stored in its elements. -/
def carries (env : Nat → Entry → Prop) : Shape → Entry → Prop
  | .owned, _ => False
  | .descriptor w, e => e = ([], w)
  | .parameter i, e => env i e
  | .field name x, e => ∃ inner, carries env x inner ∧ under name inner = e
  | .both x y, e => carries env x e ∨ carries env y e
  | .container x, e => carries env x e

/-- Every successful list contains exactly the possible paths with the
right access kind. In particular, a successful empty list covers no borrow. -/
theorem paths_exact (env : Nat → Option (List Entry)) (meaning : Nat → Entry → Prop)
    (bound : ∀ i xs, env i = some xs → ∀ e, e ∈ xs ↔ meaning i e)
    (shape : Shape) {xs : List Entry} (ok : paths env shape = some xs) (e : Entry) :
    e ∈ xs ↔ carries meaning shape e := by
  induction shape generalizing xs e with
  | owned => simp [paths] at ok; subst xs; simp [carries]
  | descriptor w => simp [paths] at ok; subst xs; simp [carries]
  | parameter i => exact bound i xs ok e
  | field name inner ih =>
    cases h : paths env inner with
    | none => simp [paths, h] at ok
    | some items =>
      simp [paths, h] at ok
      subst xs
      simp [carries, List.mem_map, ih h]
  | both left right ihl ihr =>
    cases hl : paths env left <;> cases hr : paths env right <;> simp [paths, hl, hr] at ok
    subst xs
    simp [carries, ihl hl, ihr hr]
  | container inner ih =>
    by_cases h : paths env inner = some []
    · simp [paths, h] at ok
      subst xs
      exact ih h e
    · simp [paths, h] at ok

def substitute (arguments : Nat → Shape) : Shape → Shape
  | .owned => .owned
  | .descriptor w => .descriptor w
  | .parameter i => arguments i
  | .field name x => .field name (substitute arguments x)
  | .both x y => .both (substitute arguments x) (substitute arguments y)
  | .container x => .container (substitute arguments x)

/-- Looking up an argument in the environment of the application agrees
with substituting that argument throughout the payload, at any nesting depth. -/
theorem paths_substitute (env : Nat → Option (List Entry)) (arguments : Nat → Shape)
    (body : Shape) :
    paths env (substitute arguments body) = paths (fun i => paths env (arguments i)) body := by
  induction body <;> simp [substitute, paths, *]

end Oak.BorrowPathCoverage
