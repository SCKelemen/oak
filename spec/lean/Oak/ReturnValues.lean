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

/-- A shared normal continuation can be placed after an operand even when
several branches complete normally. Returning branches bypass it. -/
theorem share_operand_continuation (e : Expr) (k : Continuation) (s : Trace) :
    bind (lower e Outcome.normal s) k = lower e k s := by
  simp only [lower_correct]
  cases eval e s <;> rfl

/-- Source evaluation accumulates the values already read. The aggregate
constructor or store continuation runs only after every operand completes. -/
def evalOperands (finish : List Nat → Trace → Outcome) :
    List Expr → List Nat → Trace → Outcome
  | [], revValues, s => finish revValues.reverse s
  | e :: rest, revValues, s =>
    bind (eval e s) fun v t => evalOperands finish rest (v :: revValues) t

/-- Each normal branch receives its own continuation for the remaining operands. -/
def lowerOperands : List Expr → (List Nat → Trace → Outcome) → Trace → Outcome
  | [], k, s => k [] s
  | e :: rest, k, s =>
    lower e (fun v t => lowerOperands rest (fun vs u => k (v :: vs) u) t) s

theorem lowerOperands_correct (es : List Expr) (finish : List Nat → Trace → Outcome)
    (revValues : List Nat) (s : Trace) :
    lowerOperands es (fun vs t => finish (revValues.reverse ++ vs) t) s =
      evalOperands finish es revValues s := by
  induction es generalizing revValues s with
  | nil => simp [evalOperands, lowerOperands]
  | cons head rest ih =>
    simp only [evalOperands, lowerOperands, lower_correct]
    congr 1
    funext v t
    simpa [List.reverse_cons, List.append_assoc] using ih (v :: revValues) t

/-- A leading Boolean guard followed by an explicit function exit. Both the
condition and the return value can observe effects of earlier expressions. -/
structure GuardedExit where
  test : Trace → Expr
  result : Trace → Expr

def runGuards : List GuardedExit → (Trace → Outcome) → Trace → Outcome
  | [], tail, s => tail s
  | g :: rest, tail, s => bind (eval (g.test s) s) fun b t =>
      if b = 0 then runGuards rest tail t else eval (.ret (g.result t)) t

/-- The short-circuit condition emitted as `selected && guard`. The literal
stands for the saved Boolean discriminator or its negation. -/
def gate (selected : Bool) (g : GuardedExit) : GuardedExit :=
  { g with test := fun t => .ifZero (.lit (if selected then 1 else 0)) (.lit 0) (g.test t) }

private theorem run_gated (selected : Bool) (gs : List GuardedExit)
    (tail : Trace → Outcome) :
    runGuards (gs.map (gate selected)) tail =
      if selected then runGuards gs tail else tail := by
  funext s
  cases selected <;> induction gs generalizing s <;> simp [runGuards, gate, eval, bind, *]

/-- Factoring the leading guards of two complementary Boolean arms preserves
the first function exit, the ordinary arm value, and every observed effect.
The source chooses an arm before its guards. The rewrite saves the selector,
runs both lists of gated guards in source order, then chooses the arm tail. -/
theorem shareReturnGuards_correct (selector : Expr) (firstPattern : Bool)
    (first second : List GuardedExit) (firstTail secondTail : Trace → Outcome) (s : Trace) :
    (bind (eval selector s) fun v t =>
      let selected := (v != 0) == firstPattern
      runGuards (first.map (gate selected))
        (runGuards (second.map (gate (!selected))) (if selected then firstTail else secondTail)) t) =
    (bind (eval selector s) fun v t =>
      if (v != 0) == firstPattern then runGuards first firstTail t
      else runGuards second secondTail t) := by
  apply congrArg (bind (eval selector s))
  funext v t
  cases ((v != 0) == firstPattern) <;> simp [run_gated]

/-- The value of a declaration prefix stands for the bindings available
to the chosen exit or normal tail. Each Boolean is a total discriminator
whose value is fixed across evaluation of the prefix. -/
def selectStableExit : List (Bool × Continuation) → Continuation → Continuation
  | [], normal => normal
  | (test, exit) :: rest, normal =>
    if test then exit else selectStableExit rest normal

/-- The source selects the arm, evaluates its prefix, then tests its
guards. The rewrite tests guards first and leaves a copy of the prefix
in each selected exit and the normal arm. -/
def factorLocalGuards (selected : Bool) (runDecls : Trace → Outcome)
    (normal : Continuation) (other : Trace → Outcome) :
    List (Bool × Continuation) → Trace → Outcome
  | [], s => if selected then bind (runDecls s) normal else other s
  | (test, exit) :: rest, s =>
    if selected && test then bind (runDecls s) exit
    else factorLocalGuards selected runDecls normal other rest s

theorem factorLocalGuards_correct (selected : Bool) (runDecls : Trace → Outcome)
    (normal : Continuation) (other : Trace → Outcome)
    (guards : List (Bool × Continuation)) (s : Trace) :
    factorLocalGuards selected runDecls normal other guards s =
      if selected then bind (runDecls s) (selectStableExit guards normal) else other s := by
  induction guards with
  | nil => rfl
  | cons g rest ih =>
    obtain ⟨test, exit⟩ := g
    cases selected <;> cases test <;> simp_all [factorLocalGuards, selectStableExit]

/-- The boundary continuation describes the rest of the run after the
chosen number of iterations. A false guard runs the suffix immediately. -/
def evalWhile (guard body : Trace → Expr) (boundary suffix : Trace → Outcome) :
    Nat → Trace → Outcome
  | 0, s => boundary s
  | n+1, s => match eval (guard s) s with
    | .returned v t => .returned v t
    | .normal b t =>
      if b = 0 then suffix t else
        match eval (body t) t with
        | .returned v u => .returned v u
        | .normal _ u => evalWhile guard body boundary suffix n u

def lowerWhile (guard body : Trace → Expr) (boundary suffix : Trace → Outcome) :
    Nat → Trace → Outcome
  | 0, s => boundary s
  | n+1, s => lower (guard s) (fun b t =>
    if b = 0 then suffix t else
      lower (body t) (fun _ u => lowerWhile guard body boundary suffix n u) t) s

/-- A transformed loop agrees on every finite unrolling, including the trace
at a return from its condition. The guard and body can depend on the trace. -/
theorem lowerWhile_correct (guard body : Trace → Expr) (boundary suffix : Trace → Outcome)
    (n : Nat) (s : Trace) :
    lowerWhile guard body boundary suffix n s = evalWhile guard body boundary suffix n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [lowerWhile, evalWhile, lower_correct]
    cases hg : eval (guard s) s with
    | returned => rfl
    | normal b t =>
      by_cases h : b = 0
      · simp [bind, h]
      · simp only [bind, h, ↓reduceIte]
        cases hb : eval (body t) t <;> simp [ih]

end Oak.ReturnValues
