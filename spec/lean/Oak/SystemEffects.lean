/-!
# System effects: one ordered sequence, under any meaning

Model for docs/spec/94-assembler.md §8 (system effects). A system-register
write, a barrier, a TLB invalidation and an exception return have no value
the assembler verifier's bit-vector model can state, so the verifier gives
them no meaning. Each is an event: an identity, the inputs on which it
runs, its operand value, and the stores and the loads made before it. The verifier
compares the machine body's events with the Oak body's pair by pair, in
order (`asm/system_effects.go`, `verifySystemEffects`).

This file proves what that comparison is worth. When it succeeds on an
input, the two sides perform the same steps in the same order on that
input, so they leave the same processor state **whatever the instructions
do**: for every state type and every step function. Nothing here says what
any instruction does; that stays trusted.

It also proves the comparison refuses the differences it must: another
count, another order of two different instructions, and a store or a
load that crosses an event.
-/

namespace Oak.SystemEffects

/-- One system effect as a side performs it, over inputs `ι`: its identity,
    the inputs on which it runs (no trap before it), its operand value, and
    the ordered stores and the ordered loads made before it. -/
structure Event (ι κ ν σ : Type) where
  key    : κ
  runs   : ι → Bool
  value  : ι → ν
  stores : ι → σ
  loads  : ι → σ

/-- What the processor is handed when an event runs. -/
structure Step (κ ν σ : Type) where
  key    : κ
  value  : ν
  stores : σ
  loads  : σ

/-- The steps a side performs on an input, in order: its events that run. -/
def performed {ι κ ν σ : Type} (x : ι) : List (Event ι κ ν σ) → List (Step κ ν σ)
  | [] => []
  | e :: rest =>
    if e.runs x then ⟨e.key, e.value x, e.stores x, e.loads x⟩ :: performed x rest
    else performed x rest

/-- The verifier's comparison at an input: the lists have one length and,
    pair by pair in order, one identity, the same condition, and — where
    the event runs — the same operand value, the same stores before it, and
    the same loads before it. -/
def Agree {ι κ ν σ : Type} (x : ι) :
    List (Event ι κ ν σ) → List (Event ι κ ν σ) → Prop
  | [], [] => True
  | m :: ms, o :: os =>
    m.key = o.key ∧ m.runs x = o.runs x ∧
      (o.runs x = true →
        m.value x = o.value x ∧ m.stores x = o.stores x ∧ m.loads x = o.loads x) ∧
      Agree x ms os
  | _, _ => False

/-- **Agreement is the same steps in the same order.** -/
theorem performed_eq_of_agree {ι κ ν σ : Type} (x : ι) :
    ∀ (machine oak : List (Event ι κ ν σ)),
      Agree x machine oak → performed x machine = performed x oak
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [Agree] at h
  | _ :: _, [], h => by simp [Agree] at h
  | m :: ms, o :: os, h => by
    simp only [Agree] at h
    obtain ⟨hkey, hruns, hvalue, hrest⟩ := h
    have ih := performed_eq_of_agree x ms os hrest
    cases hr : o.runs x with
    | false =>
      have hm : m.runs x = false := by rw [hruns, hr]
      simp [performed, hm, hr, ih]
    | true =>
      have hm : m.runs x = true := by rw [hruns, hr]
      obtain ⟨hv, hs, hl⟩ := hvalue hr
      simp [performed, hm, hr, hkey, hv, hs, hl, ih]

/-- **The same state under any meaning.** Whatever the instructions do —
    any processor state `S`, any step function — two sides the comparison
    accepts leave the same state from the same start. -/
theorem same_state_under_any_meaning {ι κ ν σ S : Type}
    (step : S → Step κ ν σ → S) (start : S) (x : ι)
    (machine oak : List (Event ι κ ν σ)) (h : Agree x machine oak) :
    (performed x machine).foldl step start = (performed x oak).foldl step start := by
  rw [performed_eq_of_agree x machine oak h]

/-- **No event is dropped or duplicated**: agreeing lists have one length. -/
theorem length_eq_of_agree {ι κ ν σ : Type} (x : ι) :
    ∀ (machine oak : List (Event ι κ ν σ)),
      Agree x machine oak → machine.length = oak.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [Agree] at h
  | _ :: _, [], h => by simp [Agree] at h
  | _ :: ms, _ :: os, h => by
    simp only [Agree] at h
    simp [length_eq_of_agree x ms os h.2.2.2]

/-- **No two different instructions change places.** -/
theorem swap_refused {ι κ ν σ : Type} (x : ι) (a b : Event ι κ ν σ)
    (different : a.key ≠ b.key) : ¬ Agree x [a, b] [b, a] := by
  intro h
  simp only [Agree] at h
  exact different h.1

/-- **No store crosses an event**: an event that runs after other stores
    on the machine than in the Oak body is refused. -/
theorem store_across_refused {ι κ ν σ : Type} (x : ι) (m o : Event ι κ ν σ)
    (runs : o.runs x = true) (moved : m.stores x ≠ o.stores x) :
    ¬ Agree x [m] [o] := by
  intro h
  simp only [Agree] at h
  exact moved (h.2.2.1 runs).2.1

/-- **No load crosses an event**: an event that runs after other loads on
    the machine than in the Oak body is refused. A system instruction may
    change what a load observes, so a load's place among the events is
    part of what the two sides must share. -/
theorem load_across_refused {ι κ ν σ : Type} (x : ι) (m o : Event ι κ ν σ)
    (runs : o.runs x = true) (moved : m.loads x ≠ o.loads x) :
    ¬ Agree x [m] [o] := by
  intro h
  simp only [Agree] at h
  exact moved (h.2.2.1 runs).2.2

/-- **No event moves across a trap**: an event that runs on an input on
    one side and not on the other is refused. -/
theorem condition_refused {ι κ ν σ : Type} (x : ι) (m o : Event ι κ ν σ)
    (differ : m.runs x ≠ o.runs x) : ¬ Agree x [m] [o] := by
  intro h
  simp only [Agree] at h
  exact differ h.2.1

end Oak.SystemEffects
