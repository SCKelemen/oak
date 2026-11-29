/-!
# Non-circular admission of excluded trap inputs

`asm/trap_domain.go` separately checks that machine traps imply collected
source traps, without assuming the machine does not trap. This theorem
states the admission rule for arbitrary result/effect observations. It
does not establish that the Go collector, executor, or decider implements
the premises, nor that an architectural exception cannot resume.
-/

namespace Oak.TrapDomainAdmission

/-- A sound (possibly incomplete) source trap collector suffices. No
machine-trap exclusion is allowed in `covered` or `collectedSound`. -/
theorem admit_on_source_returns {Input Observation : Type}
    (typed machineTrap collectedTrap sourceTrap : Input → Prop)
    (machine source : Input → Observation)
    (collectedSound : ∀ i, typed i → collectedTrap i → sourceTrap i)
    (covered : ∀ i, typed i → machineTrap i → collectedTrap i)
    (values : ∀ i, typed i → ¬ machineTrap i → machine i = source i) :
    ∀ i, typed i → ¬ sourceTrap i →
      ¬ machineTrap i ∧ machine i = source i := by
  intro i hi returns
  have noMachineTrap : ¬ machineTrap i := by
    intro traps
    exact returns (collectedSound i hi (covered i hi traps))
  exact ⟨noMachineTrap, values i hi noMachineTrap⟩

/-- Header guards execute even on the exiting iteration. A body trap is
covered only under the source continue condition. `State` is the selected
coupled symbolic state; soundness of that coupling is not established here. -/
theorem admit_loop_iteration {State : Type}
    (reached continues machineHeader machineBody : State → Prop)
    (collectedHeader collectedBody sourceHeader sourceBody : State → Prop)
    (headerSound : ∀ s, reached s → collectedHeader s → sourceHeader s)
    (bodySound : ∀ s, reached s → continues s → collectedBody s → sourceBody s)
    (headerCovered : ∀ s, reached s → machineHeader s → collectedHeader s)
    (bodyCovered : ∀ s, reached s → continues s → machineBody s →
      collectedHeader s ∨ collectedBody s) :
    ∀ s, reached s → ¬ sourceHeader s →
      ¬ machineHeader s ∧
        (continues s → ¬ sourceBody s → ¬ machineBody s) := by
  intro s hr noHeader
  constructor
  · intro traps
    exact noHeader (headerSound s hr (headerCovered s hr traps))
  · intro hc noBody traps
    cases bodyCovered s hr hc traps with
    | inl header => exact noHeader (headerSound s hr header)
    | inr body => exact noBody (bodySound s hr hc body)

/-- A trap projected at the actual first entry may justify a peeled
guard. Projection and collector soundness are explicit premises: an
arbitrary later iteration is not such an entry, and a body trap requires
source continuation. Source path guards are included in the predicates. -/
theorem first_iteration_trap_sound {Input State : Type}
    (entry : Input → State)
    (header body continues : State → Prop) (projected sourceTrap : Input → Prop)
    (projection : ∀ i, projected i →
      header (entry i) ∨ (continues (entry i) ∧ body (entry i)))
    (headerSound : ∀ i, header (entry i) → sourceTrap i)
    (bodySound : ∀ i, continues (entry i) → body (entry i) → sourceTrap i) :
    ∀ i, projected i → sourceTrap i := by
  intro i hp
  cases projection i hp with
  | inl header => exact headerSound i header
  | inr body => exact bodySound i body.1 body.2

/-- Trap freedom for a finite prefix of an abstract loop trajectory. At
zero remaining bodies the header still executes. `next` and `continues`
are source operations; relating them to machine execution is a separate
coupling obligation, not encoded by this predicate. -/
def LoopTrapFree {State : Type}
    (header body continues : State → Prop) (next : State → State) :
    Nat → State → Prop
  | 0, s => ¬ header s
  | n + 1, s => ¬ header s ∧
      (continues s → ¬ body s ∧ LoopTrapFree header body continues next n (next s))

/-- Separate, non-circular phase obligations compose along every finite
source-safe prefix, provided source reachability is preserved. This does
not establish termination or architectural exception non-resumption. -/
theorem admit_loop_prefix {State : Type}
    (reached continues machineHeader machineBody sourceHeader sourceBody : State → Prop)
    (next : State → State)
    (reachStep : ∀ s, reached s → continues s → reached (next s))
    (phases : ∀ s, reached s → ¬ sourceHeader s →
      ¬ machineHeader s ∧ (continues s → ¬ sourceBody s → ¬ machineBody s)) :
    ∀ n s, reached s → LoopTrapFree sourceHeader sourceBody continues next n s →
      LoopTrapFree machineHeader machineBody continues next n s := by
  intro n
  induction n with
  | zero =>
    intro s hr safe
    exact (phases s hr safe).1
  | succ n ih =>
    intro s hr safe
    have phase := phases s hr safe.1
    refine ⟨phase.1, ?_⟩
    intro hc
    have rest := safe.2 hc
    exact ⟨phase.2 hc rest.1, ih (next s) (reachStep s hr hc) rest.2⟩

/-- A machine loop whose body runs on exactly the source iterations may
still evaluate an extra header where the source skips the loop. Transfer
of a safe prefix requires that this header is total at its entry state.
No condition on a hypothetical later iteration is needed on that path. -/
theorem admit_extra_machine_entry {State : Type}
    (sourceReached machineReached continues machineHeader machineBody sourceHeader sourceBody : State → Prop)
    (next : State → State)
    (extraStops : ∀ s, machineReached s → ¬ sourceReached s → ¬ continues s)
    (extraHeader : ∀ s, machineReached s → ¬ sourceReached s → ¬ machineHeader s)
    (both : ∀ n s, machineReached s → sourceReached s →
      LoopTrapFree sourceHeader sourceBody continues next n s →
      LoopTrapFree machineHeader machineBody continues next n s) :
    ∀ n s, machineReached s →
      (sourceReached s → LoopTrapFree sourceHeader sourceBody continues next n s) →
      LoopTrapFree machineHeader machineBody continues next n s := by
  intro n s hm safe
  by_cases hs : sourceReached s
  · exact both n s hm hs (safe hs)
  · cases n with
    | zero => exact extraHeader s hm hs
    | succ n => exact ⟨extraHeader s hm hs, fun h => False.elim (extraStops s hm hs h)⟩

/-- The positive Boolean connectives distributed by the native trap checker.
An atom denotes the low bit of an arbitrary machine term. -/
inductive Guard (Atom : Type) where
  | yes
  | no
  | atom (a : Atom)
  | both (l r : Guard Atom)
  | either (l r : Guard Atom)

def Guard.holds {Atom : Type} (v : Atom → Prop) : Guard Atom → Prop
  | .yes => True
  | .no => False
  | .atom a => v a
  | .both l r => l.holds v ∧ r.holds v
  | .either l r => l.holds v ∨ r.holds v

def Guard.casesOf {Atom : Type} : Guard Atom → List (List Atom)
  | .yes => [[]]
  | .no => []
  | .atom a => [[a]]
  | .both l r => l.casesOf.flatMap (fun a => r.casesOf.map (fun b => a ++ b))
  | .either l r => l.casesOf ++ r.casesOf

/-- Distributing conjunction over alternatives preserves exactly the
inputs where the original guarded trap fires. -/
theorem guard_cases_exact {Atom : Type} (g : Guard Atom) (v : Atom → Prop) :
    g.holds v ↔ ∃ row ∈ g.casesOf, ∀ a ∈ row, v a := by
  induction g with
  | yes => simp [Guard.holds, Guard.casesOf]
  | no => simp [Guard.holds, Guard.casesOf]
  | atom a => simp [Guard.holds, Guard.casesOf]
  | either l r hl hr =>
    simp only [Guard.holds, Guard.casesOf, List.mem_append, hl, hr]
    constructor
    · rintro (⟨row, h, hv⟩ | ⟨row, h, hv⟩)
      · exact ⟨row, Or.inl h, hv⟩
      · exact ⟨row, Or.inr h, hv⟩
    · rintro ⟨row, h | h, hv⟩
      · exact Or.inl ⟨row, h, hv⟩
      · exact Or.inr ⟨row, h, hv⟩
  | both l r hl hr =>
    simp only [Guard.holds, Guard.casesOf, List.mem_flatMap, List.mem_map, hl, hr]
    constructor
    · rintro ⟨⟨a, ha, hva⟩, ⟨b, hb, hvb⟩⟩
      refine ⟨a ++ b, ⟨a, ha, b, hb, rfl⟩, ?_⟩
      intro x hx
      exact (List.mem_append.mp hx).elim (hva x) (hvb x)
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, hv⟩
      exact ⟨⟨a, ha, fun x hx => hv x (List.mem_append_left b hx)⟩,
        ⟨b, hb, fun x hx => hv x (List.mem_append_right a hx)⟩⟩

/-- A source case can be chosen independently for each feasible machine
case. Its atoms must follow from the machine case and the entry facts at
the same state. Different cases may use different source checks. -/
theorem guard_coverage {Atom : Type} (machine source : Guard Atom)
    (v : Atom → Prop) (entry : Prop)
    (covered : ∀ row ∈ machine.casesOf, entry → (∀ a ∈ row, v a) →
      ∃ src ∈ source.casesOf, ∀ b ∈ src, v b) :
    entry → machine.holds v → source.holds v := by
  intro hentry hmachine
  obtain ⟨row, hr, hv⟩ := (guard_cases_exact machine v).mp hmachine
  exact (guard_cases_exact source v).mpr (covered row hr hentry hv)

/-- A memory selector may choose between two versions of a nested lookup.
After specializing a guard, each trapping machine row must imply the whole
source trap for that choice. The hypotheses expose the required direction
of each specialization and retain the original entry premise. -/
theorem guard_coverage_by_choice {Atom : Type} (v : Atom → Prop) (entry : Prop)
    (choice : Bool) (machine source : Guard Atom) (rowsOf : Bool → Guard Atom)
    (specializes : ∀ b, choice = b → machine.holds v → (rowsOf b).holds v)
    (covered : ∀ b, choice = b → ∀ row ∈ (rowsOf b).casesOf,
      entry → (∀ a ∈ row, v a) → source.holds v) :
    entry → machine.holds v → source.holds v := by
  intro hentry hmachine
  have h := specializes choice rfl hmachine
  obtain ⟨row, hr, hv⟩ := (guard_cases_exact (rowsOf choice) v).mp h
  exact covered choice rfl row hr hentry hv

/-- An implication proved only after excluding the machine trap is
vacuous: it cannot justify that exclusion. -/
theorem circular_premise_is_vacuous {Input : Type}
    (machineTrap sourceTrap : Input → Prop) :
    ∀ i, ¬ machineTrap i → machineTrap i → sourceTrap i := by
  intro i returns traps
  exact False.elim (returns traps)

/-- Equal return values do not justify an extra trap at an unsampled input. -/
theorem rare_trap_counterexample :
    (∀ i : Nat, i ≠ 1234 → i = i) ∧
    ¬ (∀ i : Nat, i = 1234 → False) := by
  constructor
  · intro i _
    rfl
  · intro covered
    exact covered 1234 rfl

end Oak.TrapDomainAdmission
