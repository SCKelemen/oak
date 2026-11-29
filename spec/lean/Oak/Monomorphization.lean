import Oak.Modules

namespace Oak.Monomorphization

/-! # Generic-ADT monomorphization

Model for the backend's specialization step (codegen/mono.go, fed by the
type checker's instantiation records in typechecker/mono.go): a generic ADT
template is its list of variants — a tag paired with an optional payload
type over parameters — and instantiation substitutes the parameters in
every payload while touching nothing else. Laws proven:

- substitution preserves the variant count and every tag, in order
  (dispatch structure is instantiation-invariant, so the tag-guarded C
  lowering of `Oak.ADTSemantics` transfers to every instantiation);
- payloads are substituted exactly, and payload-less variants stay
  payload-less;
- agreement on instantiated variants forces agreement on the arguments they use;
- the fallback symbol preserves the template and all argument atoms, even
  when underscores make their customary flat spelling ambiguous. -/

open Oak.Modules.Mangle

/-- Components in a disambiguated specialization symbol (after its fixed
compiler prefix). This follows the Go escape and trailing separator for
each component. The template name is the first component. -/
def encodeArgs : List (List Nat) → List Nat
  | [] => []
  | component :: rest => escape component ++ 95 :: 95 :: encodeArgs rest

/-- A collision in the escaped form identifies the entire ordered tuple. -/
theorem encodeArgs_injective (xs ys : List (List Nat))
    (hx : ∀ x ∈ xs, Runes x) (hy : ∀ y ∈ ys, Runes y)
    (heq : encodeArgs xs = encodeArgs ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      have h := congrArg List.length heq
      simp [encodeArgs] at h
  | cons x xs ih =>
    cases ys with
    | nil =>
      have h := congrArg List.length heq
      simp [encodeArgs] at h
    | cons y ys =>
      have hx' := hx x (by simp)
      have hy' := hy y (by simp)
      have h := congrArg splitDouble heq
      simp only [encodeArgs, splitDouble_append _ _ (escape_noDouble x hx') (escape_lastNe95 x hx'),
        splitDouble_append _ _ (escape_noDouble y hy') (escape_lastNe95 y hy'), Option.some.injEq,
        Prod.mk.injEq] at h
      have head := escape_injective x y hx' hy' h.1
      have tail := ih ys (fun z hz => hx z (by simp [hz])) (fun z hz => hy z (by simp [hz])) h.2
      rw [head, tail]

/-- Selecting a short or disambiguated symbol follows the checker's two
lookups. A prior selection remains usable when validating a rewritten tree
that now contains a generated declaration with the same spelling. -/
def chooseSymbol {α β : Type} [DecidableEq α] (owner : β → Option α)
    (inst : α) (short fallback : β) (reserved : Bool) : Option (β × Bool) :=
  match owner short with
  | some previous => if previous = inst then some (short, true) else chooseFallback
  | none => if reserved then chooseFallback else some (short, false)
where
  chooseFallback :=
    match owner fallback with
    | none => some (fallback, false)
    | some previous => if previous = inst then some (fallback, true) else none

/-- A cache hit always names exactly the requested tuple. A new entry
always occupies a previously unused name. This holds even if the caller
supplies a poor short spelling or the two candidate symbols coincide. -/
theorem chooseSymbol_owner {α β : Type} [DecidableEq α] (owner : β → Option α)
    (inst : α) (short fallback symbol : β) (reserved cached : Bool)
    (selected : chooseSymbol owner inst short fallback reserved = some (symbol, cached)) :
    owner symbol = (if cached then some inst else none) := by
  unfold chooseSymbol chooseSymbol.chooseFallback at selected
  split at selected <;> split at selected
  all_goals first
    | split at selected <;> first | split at selected <;> simp_all | simp_all
    | simp_all

/-- A payload type over parameters: a parameter reference or a ground type. -/
inductive PayloadType (α : Type)
  | param (index : Nat)
  | ground (name : α)
  deriving DecidableEq

/-- One variant: a tag and an optional payload. -/
structure Variant (α : Type) where
  tag : String
  payload : Option (PayloadType α)
  deriving DecidableEq

/-- Substituting the arguments into one payload type. -/
def substPayload {α : Type} (args : List α) (fallback : α) :
    PayloadType α → α
  | .param index => args.getD index fallback
  | .ground name => name

/-- Instantiating a template: substitute in every variant's payload. -/
def instantiate {α : Type} (args : List α) (fallback : α)
    (template : List (Variant α)) : List (Variant α) :=
  template.map fun variant =>
    { tag := variant.tag
      payload := variant.payload.map (fun p => .ground (substPayload args fallback p)) }

/-- **Variant count is preserved.** -/
theorem instantiate_length {α : Type} (args : List α) (fallback : α)
    (template : List (Variant α)) :
    (instantiate args fallback template).length = template.length :=
  List.length_map ..

/-- **Every tag is preserved, in order**: dispatch structure is
    instantiation-invariant. -/
theorem instantiate_tags {α : Type} (args : List α) (fallback : α)
    (template : List (Variant α)) :
    (instantiate args fallback template).map Variant.tag = template.map Variant.tag := by
  induction template with
  | nil => rfl
  | cons variant rest ih =>
    simp only [instantiate, List.map_cons] at ih ⊢
    exact congrArg (variant.tag :: ·) ih

/-- **Payload-less variants stay payload-less; payload variants stay
    payload variants** (substitution never invents or drops a payload). -/
theorem instantiate_payload_shape {α : Type} (args : List α) (fallback : α)
    (template : List (Variant α)) (i : Nat) (hi : i < template.length) :
    ((instantiate args fallback template)[i]'(by
      rw [instantiate_length]; exact hi)).payload.isSome =
      (template[i]'hi).payload.isSome := by
  simp [instantiate]

/-- **Substitution is exact**: a payload referencing parameter `k` becomes
    exactly argument `k` (in range). -/
theorem substPayload_param {α : Type} (args : List α) (fallback : α)
    (k : Nat) (hk : k < args.length) :
    substPayload args fallback (.param k) = args[k]'hk := by
  simp [substPayload, List.getD, List.getElem?_eq_getElem hk]

/-- **Ground payloads are untouched.** -/
theorem substPayload_ground {α : Type} (args : List α) (fallback : α)
    (name : α) : substPayload args fallback (.ground name) = name := rfl

/-- **Instantiation identity**: instantiating one template with different
    in-range argument lists differs whenever some referenced parameter's
    arguments differ — two instantiations agree only when every parameter
    a payload actually references receives an equal argument. -/
theorem instantiate_injective_on_used {α : Type} (fallback : α)
    (template : List (Variant α)) (args₁ args₂ : List α) (k : Nat)
    (h₁ : k < args₁.length) (h₂ : k < args₂.length)
    (i : Nat) (hi : i < template.length)
    (huse : (template[i]'hi).payload = some (.param k))
    (heq : instantiate args₁ fallback template = instantiate args₂ fallback template) :
    args₁[k]'h₁ = args₂[k]'h₂ := by
  have hlen := instantiate_length args₁ fallback template
  have hcell : ((instantiate args₁ fallback template)[i]'(by rw [hlen]; exact hi)) =
      ((instantiate args₂ fallback template)[i]'(by
        rw [instantiate_length]; exact hi)) := by
    simp [heq]
  simp [instantiate, huse] at hcell
  rw [substPayload_param args₁ fallback k h₁, substPayload_param args₂ fallback k h₂] at hcell
  exact hcell

end Oak.Monomorphization
