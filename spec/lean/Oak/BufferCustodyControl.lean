import Oak.BufferCustody

/-! Control flow for one tracked outer buffer binding. False denotes live
custody and true denotes consumed custody. Branch tests may choose either
arm. A loop may perform any finite number of iterations and a break targets
the innermost loop. Fresh iteration-local bindings are checked independently.

The control rules are the per-binding interpretation of the sets in
borrowchecker/custody_control.go. The operational semantics includes faults
as explicit outcomes, so an accepted program cannot move or read an already
consumed binding on any finite execution. -/

namespace Oak.BufferCustodyControl

inductive Cmd where
  | skip | use | move | stop
  | seq (first second : Cmd) | choice (left right : Cmd) | loop (body : Cmd)

inductive Result where
  | next (consumed : Bool)
  | stopped (consumed : Bool)
  | fault

inductive Run : Cmd → Bool → Result → Prop where
  | skip : Run .skip s (.next s)
  | useLive : Run .use false (.next false)
  | useDead : Run .use true .fault
  | moveLive : Run .move false (.next true)
  | moveDead : Run .move true .fault
  | stop : Run .stop s (.stopped s)
  | seqNext : Run a s (.next t) → Run b t r → Run (.seq a b) s r
  | seqStop : Run a s (.stopped t) → Run (.seq a b) s (.stopped t)
  | seqFault : Run a s .fault → Run (.seq a b) s .fault
  | left : Run a s r → Run (.choice a b) s r
  | right : Run b s r → Run (.choice a b) s r
  | loopExit : Run (.loop body) s (.next s)
  | loopStop : Run body s (.stopped t) → Run (.loop body) s (.next t)
  | loopFault : Run body s .fault → Run (.loop body) s .fault
  | loopNext : Run body s (.next t) → Run (.loop body) t r → Run (.loop body) s r

/-- No path, or the upper bound on whether one of the paths consumed the binding. -/
abbrev Paths := Option Bool

def join : Paths → Paths → Paths
  | none, b => b
  | a, none => a
  | some a, some b => some (a || b)

def Covers : Paths → Bool → Prop
  | none, _ => False
  | some upper, actual => actual ≤ upper

theorem join_left {a b : Paths} {s} (h : Covers a s) : Covers (join a b) s := by
  cases a with
  | none => exact False.elim h
  | some x =>
    cases b with
    | none => exact h
    | some y => cases x <;> cases y <;> cases s <;> simp_all [Covers, join]

theorem join_right {a b : Paths} {s} (h : Covers b s) : Covers (join a b) s := by
  cases b with
  | none => exact False.elim h
  | some y =>
    cases a with
    | none => exact h
    | some x => cases x <;> cases y <;> cases s <;> simp_all [Covers, join]

structure Exits where
  next : Paths
  stopped : Paths

def Admits (e : Exits) : Result → Prop
  | .fault => False
  | .next s => Covers e.next s
  | .stopped s => Covers e.stopped s

/-- A taken backedge must preserve the loop head's incoming upper bound.
A move followed by a break need only contribute to the loop's exit. -/
inductive Checks : Cmd → Bool → Exits → Prop where
  | skip : Checks .skip s ⟨some s, none⟩
  | use : Checks .use false ⟨some false, none⟩
  | move : Checks .move false ⟨some true, none⟩
  | stop : Checks .stop s ⟨none, some s⟩
  | seqStop : Checks a s ⟨none, p⟩ → Checks (.seq a b) s ⟨none, p⟩
  | seq : Checks a s ⟨some mid, p⟩ → Checks b mid out →
      Checks (.seq a b) s ⟨out.next, join p out.stopped⟩
  | choice : Checks a s x → Checks b s y →
      Checks (.choice a b) s ⟨join x.next y.next, join x.stopped y.stopped⟩
  | loop : Checks b s out → (∀ t, Covers out.next t → t ≤ s) →
      Checks (.loop b) s ⟨join (some s) out.stopped, none⟩

private theorem choiceL {x y : Exits} {r} (h : Admits x r) :
    Admits ⟨join x.next y.next, join x.stopped y.stopped⟩ r := by
  cases r with
  | fault => exact h
  | next _ => exact join_left h
  | stopped _ => exact join_left h

private theorem choiceR {x y : Exits} {r} (h : Admits y r) :
    Admits ⟨join x.next y.next, join x.stopped y.stopped⟩ r := by
  cases r with
  | fault => exact h
  | next _ => exact join_right h
  | stopped _ => exact join_right h

private theorem afterSeq {out : Exits} {p r} (h : Admits out r) :
    Admits ⟨out.next, join p out.stopped⟩ r := by
  cases r with
  | fault => exact h
  | next _ => exact h
  | stopped _ => exact join_right h

theorem sound {cmd : Cmd} {actual : Bool} {result : Result}
    (run : Run cmd actual result) {upper exits} (checked : Checks cmd upper exits)
    (start : actual ≤ upper) : Admits exits result := by
  induction run generalizing upper exits with
  | skip | stop => cases checked; exact start
  | useLive | moveLive => cases checked; exact fun k => k
  | useDead | moveDead => cases checked; exact Bool.noConfusion (start rfl)
  | seqNext _ _ first second =>
    cases checked with
    | seqStop a => exact False.elim (first a start)
    | seq a b => exact afterSeq (second b (first a start))
  | seqStop _ first =>
    cases checked with
    | seqStop a => exact first a start
    | seq a _ => exact join_left (first a start)
  | seqFault _ first =>
    change False
    cases checked with
    | seqStop a => exact first a start
    | seq a _ => exact first a start
  | left _ ih => cases checked with | choice a _ => exact choiceL (ih a start)
  | right _ ih => cases checked with | choice _ b => exact choiceR (ih b start)
  | loopExit => cases checked with | loop _ _ => exact join_left start
  | loopStop _ ih => cases checked with | loop b _ => exact join_right (ih b start)
  | loopFault _ ih => change False; cases checked with | loop b _ => exact ih b start
  | loopNext _ _ body tail =>
    cases checked with
    | loop b stable => exact tail (.loop b stable) (stable _ (body b start))

theorem no_custody_fault (checked : Checks cmd initial exits) :
    ¬ Run cmd initial .fault := fun run => sound run checked (fun h => h)

end Oak.BufferCustodyControl
