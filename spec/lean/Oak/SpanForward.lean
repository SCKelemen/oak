/-!
# The register budget: single-use span locals forwarded

A span local used once, in the statement that follows its declaration, as an
argument of a call, is replaced by its defining expression at that use
(docs/spec/94-assembler.md §9 "The register budget"): the callee-saved pair
the local would have taken is not needed. The model: a small expression
language with `let`; the theorem is that `let x = a in f x`, with `x` used
once and `a` pure, evaluates as `f a`.
-/

namespace Oak.SpanForward

/-- Expressions: a variable, a literal, an application of a pure function
to an argument, a let binding. -/
inductive Expr
  | var (x : String)
  | lit (n : Nat)
  | app (f : Nat → Nat) (arg : Expr)
  | letIn (x : String) (a : Expr) (body : Expr)

/-- The environment with `x` bound. -/
def bind (env : String → Nat) (x : String) (v : Nat) : String → Nat :=
  fun y => if y = x then v else env y

/-- Evaluation: a let binds the value of `a` for the body. -/
def eval (env : String → Nat) : Expr → Nat
  | .var x => env x
  | .lit n => n
  | .app f arg => f (eval env arg)
  | .letIn x a body => eval (bind env x (eval env a)) body

/-- `e[x := a]`. -/
def subst (x : String) (a : Expr) : Expr → Expr
  | .var y => if y = x then a else .var y
  | .lit n => .lit n
  | .app f arg => .app f (subst x a arg)
  | .letIn y b body => .letIn y (subst x a b) (if y = x then body else subst x a body)

/-- The forwarded call: `let x = a in f x` is `f a`. -/
theorem let_forward (env : String → Nat) (x : String) (a : Expr) (f : Nat → Nat) :
    eval env (.letIn x a (.app f (.var x))) = eval env (.app f a) := by
  simp [eval, bind]

/-- More generally, the argument's occurrence is the let's value: the
substitution reads as the binding wherever the body only reads `x` and
does not rebind it (the forwarded span is used once, as an argument). -/
theorem eval_subst_app (env : String → Nat) (x : String) (a arg : Expr) (f : Nat → Nat)
    (h : eval env (subst x a arg) = eval (bind env x (eval env a)) arg) :
    eval env (subst x a (.app f arg)) = eval env (.letIn x a (.app f arg)) := by
  simp [eval, subst, h]

/-- Initializing a descriptor may trap or change observable state. -/
inductive Outcome (σ α : Type) where
  | trap (state : σ)
  | value (state : σ) (result : α)

abbrev Action (σ α : Type) := σ → Outcome σ α

def thenDo (first : Action σ α) (next : α → Action σ β) : Action σ β :=
  fun state => match first state with
    | .trap final => .trap final
    | .value final x => next x final

/-- Moving a descriptor into an unconditional call preserves its trap,
effects and value if every earlier argument is a total read and its
combined value is stable across the initializer. Literal arguments are
always stable; arbitrary reads are stable when the initializer leaves
state unchanged. Later arguments and the call may have arbitrary effects. -/
theorem forward_after_stable_reads (init : Action σ α) (read : σ → β)
    (rest : β → α → Action σ γ)
    (stable : ∀ s s' x, init s = .value s' x → read s' = read s) :
    thenDo init (fun x s' => rest (read s') x s') =
      fun s => thenDo init (rest (read s)) s := by
  funext s
  cases h : init s with
  | trap final => simp [thenDo, h]
  | value final x => simp [thenDo, h, stable s final x h]

end Oak.SpanForward
