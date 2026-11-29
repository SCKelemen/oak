namespace Oak.ReturnValues

/-- Scalar expressions with an observable left-to-right trace and a function return. -/
inductive Expr where
  | lit (v : Nat)
  | observe (v : Nat)
  | binary (op : Nat → Nat → Nat) (left right : Expr)
  | ifZero (test yes no : Expr)
  | ret (value : Expr)

abbrev Trace := List Nat

inductive Outcome where
  | normal (v : Nat) (trace : Trace)
  | returned (v : Nat) (trace : Trace)
  deriving DecidableEq

abbrev Continuation := Nat → Trace → Outcome

def bind : Outcome → Continuation → Outcome
  | .normal v s, k => k v s
  | .returned v s, _ => .returned v s

theorem bind_assoc (r : Outcome) (k h : Continuation) :
    bind (bind r k) h = bind r (fun n s => bind (k n s) h) := by
  cases r <;> rfl

theorem bind_return (r : Outcome) (k : Continuation) :
    bind (bind r Outcome.returned) k = bind r Outcome.returned := by
  cases r <;> rfl

def eval : Expr → Trace → Outcome
  | .lit v, s => .normal v s
  | .observe v, s => .normal v (v :: s)
  | .binary f a b, s => bind (eval a s) fun x s' =>
      bind (eval b s') fun y s'' => .normal (f x y) s''
  | .ifZero t a b, s => bind (eval t s) fun v s' =>
      if v = 0 then eval a s' else eval b s'
  | .ret x, s => bind (eval x s) Outcome.returned

/-- Evaluation order of the scalar continuation rewrite. Earlier operands are
    captured before their successors, and each return discards the continuation. -/
def lower : Expr → Continuation → Trace → Outcome
  | .lit v, k, s => k v s
  | .observe v, k, s => k v (v :: s)
  | .binary f a b, k, s => lower a (fun x s' =>
      lower b (fun y s'' => k (f x y) s'') s') s
  | .ifZero t a b, k, s => lower t (fun v s' =>
      if v = 0 then lower a k s' else lower b k s') s
  | .ret x, _, s => lower x Outcome.returned s

/-- Every scalar term preserves its value, function-exit choice and trace
    in every enclosing continuation. -/
theorem lower_correct (e : Expr) (k : Continuation) (s : Trace) :
    lower e k s = bind (eval e s) k := by
  induction e generalizing k s with
  | lit | observe => rfl
  | binary op left right ihl ihr =>
    simp only [lower, eval, ihl, ihr, bind_assoc]
    rfl
  | ifZero test yes no iht ihy ihn =>
    simp only [lower, eval, iht, ihy, ihn, bind_assoc]
    congr 1
    funext v s'
    split <;> rfl
  | ret val ih =>
    simp only [lower, eval, ih, bind_return]

end Oak.ReturnValues
