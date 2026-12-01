/-!
# Non-circular admission of excluded trap inputs

`asm/trap_domain.go` separately checks that machine traps imply collected
source traps, without assuming the machine does not trap, and, since
2026-11-30, that collected source traps imply machine traps. These
theorems state the admission rule for arbitrary result/effect
observations: first the one-way rule and what it leaves open, then the
two-way rule and what it is worth (`admit_two_way`,
`two_way_outcomes_equal`). They do not establish that the Go collector,
executor, or decider implements the premises (the two-way rule needs the
collector complete as well as sound), nor that an architectural exception
cannot resume.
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

/-! ## Two-way admission

The one-way rule above leaves the inputs on which the source traps without
any obligation: a machine body that drops an assert satisfies every premise
of `admit_on_source_returns`. The two-way rule adds the converse coverage,
and needs the collector to be complete as well as sound. -/

/-- The one-way premises do not exclude a machine that returns where the
source traps: a source that always traps, a machine that never does, and an
empty collector satisfy all three of them. -/
theorem one_way_admits_a_dropped_guard :
    ∃ (machineTrap collectedTrap sourceTrap : Nat → Prop) (machine source : Nat → Nat),
      (∀ i, collectedTrap i → sourceTrap i) ∧
      (∀ i, machineTrap i → collectedTrap i) ∧
      (∀ i, ¬ machineTrap i → machine i = source i) ∧
      ∃ i, sourceTrap i ∧ ¬ machineTrap i :=
  ⟨fun _ => False, fun _ => False, fun _ => True, fun i => i, fun i => i,
    fun _ h => h.elim, fun _ h => h, fun _ _ => rfl, 0, trivial, fun h => h⟩

/-- Two-way admission: with a collector that is sound and complete, machine
traps covered by collected traps, and collected traps covered by machine
traps, the machine traps exactly where the source traps, and where neither
does the observations agree. No machine-trap exclusion is allowed in
`covered`; `coveredBack` is the converse and may be decided however the
implication is decided, since assuming the machine does not trap is the
contrapositive of the claim and not a circular premise there. -/
theorem admit_two_way {Input Observation : Type}
    (typed machineTrap collectedTrap sourceTrap : Input → Prop)
    (machine source : Input → Observation)
    (collectedSound : ∀ i, typed i → collectedTrap i → sourceTrap i)
    (collectedComplete : ∀ i, typed i → sourceTrap i → collectedTrap i)
    (covered : ∀ i, typed i → machineTrap i → collectedTrap i)
    (coveredBack : ∀ i, typed i → collectedTrap i → machineTrap i)
    (values : ∀ i, typed i → ¬ machineTrap i → machine i = source i) :
    ∀ i, typed i →
      (sourceTrap i ↔ machineTrap i) ∧ (¬ sourceTrap i → machine i = source i) := by
  intro i hi
  have forward : machineTrap i → sourceTrap i :=
    fun traps => collectedSound i hi (covered i hi traps)
  have backward : sourceTrap i → machineTrap i :=
    fun traps => coveredBack i hi (collectedComplete i hi traps)
  exact ⟨⟨backward, forward⟩, fun returns => values i hi (fun traps => returns (forward traps))⟩

/-- What the two-way admission is worth, as outcomes: a run is `none` when
it traps and `some` observation when it returns. If the trap predicates are
exact for their runs, the two coverage obligations and agreement wherever
both return make the outcomes equal on every well-typed input. Without
`coveredBack` the case of a returning machine and a trapping source stays
open, which is the hole `one_way_admits_a_dropped_guard` exhibits.
The trap kind and the stores made before a trap are not part of `none`:
they are not claimed. -/
theorem two_way_outcomes_equal {Input Observation : Type}
    (typed machineTrap collectedTrap : Input → Prop)
    (machineRun sourceRun : Input → Option Observation)
    (collectedExact : ∀ i, typed i → (collectedTrap i ↔ sourceRun i = none))
    (machineExact : ∀ i, typed i → (machineTrap i ↔ machineRun i = none))
    (covered : ∀ i, typed i → machineTrap i → collectedTrap i)
    (coveredBack : ∀ i, typed i → collectedTrap i → machineTrap i)
    (values : ∀ i, typed i → ∀ m s, machineRun i = some m → sourceRun i = some s → m = s) :
    ∀ i, typed i → machineRun i = sourceRun i := by
  intro i hi
  cases h : machineRun i with
  | none =>
    have traps : machineTrap i := (machineExact i hi).mpr h
    exact ((collectedExact i hi).mp (covered i hi traps)).symm
  | some m =>
    cases hs : sourceRun i with
    | none =>
      -- The source traps and the machine returned: the converse coverage
      -- is exactly what excludes this case.
      have traps : machineTrap i := coveredBack i hi ((collectedExact i hi).mpr hs)
      have none := (machineExact i hi).mp traps
      rw [h] at none
      cases none
    | some s => rw [values i hi m s h hs]

/-- The comparison is of trap sets, never of individual guards. A source
guard whose trap lies inside an earlier guard's trap (the bound of `s[0]`
after `assert(len(s) >= 1)`) may be dropped by the machine: the union is
unchanged, so the converse coverage still holds. -/
theorem elided_guard_inside_trap_set {Input : Type}
    (typed kept elided machineTrap : Input → Prop)
    (inside : ∀ i, typed i → elided i → kept i)
    (keptCovered : ∀ i, typed i → kept i → machineTrap i) :
    ∀ i, typed i → (kept i ∨ elided i) → machineTrap i := by
  intro i hi trap
  cases trap with
  | inl k => exact keptCovered i hi k
  | inr e => exact keptCovered i hi (inside i hi e)

/-- A fact from outside the body can stand in for a dropped guard only as a
premise that holds on every well-typed input. Coverage proved under a fact
transfers to the well-typed inputs exactly when the fact is established
there; nothing weaker is admitted. -/
theorem coverage_under_established_fact {Input : Type}
    (typed fact sourceTrap machineTrap : Input → Prop)
    (established : ∀ i, typed i → fact i)
    (coveredUnderFact : ∀ i, typed i → fact i → sourceTrap i → machineTrap i) :
    ∀ i, typed i → sourceTrap i → machineTrap i :=
  fun i hi traps => coveredUnderFact i hi (established i hi) traps

/-- The machine's end for its k-th guard is "guards 1 to k-1 passed and
guard k failed", while a source trap carries only its own condition. The
checker walks one end's conjuncts in order: each either follows from the
source trap's path, or failing it (with the earlier conjuncts holding) is
itself a machine trap, namely another end with the same earlier conjuncts
and the negated last one. Then the path implies the machine trap: at the
first conjunct that fails the machine trapped there, and if none fails the
end itself holds. This is `guardChainCovers` in `asm/trap_domain.go`; that
the Go code finds such ends by term identity is not established here. -/
theorem guard_chain_covers (path machineTrap : Prop) (conjuncts : List Prop)
    (step : ∀ pre q post, conjuncts = pre ++ q :: post →
      (path → q) ∨ ((∀ p ∈ pre, p) → ¬ q → machineTrap))
    (last : (∀ q ∈ conjuncts, q) → machineTrap) : path → machineTrap := by
  intro onPath
  have go : ∀ (post pre : List Prop), conjuncts = pre ++ post →
      (∀ p ∈ pre, p) → machineTrap := by
    intro post
    induction post with
    | nil =>
      intro pre h hpre
      apply last
      intro q hq
      rw [h, List.append_nil] at hq
      exact hpre q hq
    | cons q rest ih =>
      intro pre h hpre
      by_cases hq : q
      · apply ih (pre ++ [q])
        · rw [h]; simp
        · intro p hp
          rcases List.mem_append.mp hp with h1 | h1
          · exact hpre p h1
          · have same : p = q := by simpa using h1
            rw [same]; exact hq
      · cases step pre q rest h with
        | inl holds => exact absurd (holds onPath) hq
        | inr escape => exact escape hpre hq
  exact go conjuncts [] (by simp) (by intro p hp; cases hp)

/-- The converse decided from the machine's side. The ends of a run cover
every input, so an input on which the machine does not trap satisfies the
facts of some returning end; if on each returning end those facts (the
branch conditions and the negation of every guard passed) refute every
source trap, the source traps only where the machine does. That the Go
executor's ends cover every input is the hypothesis `cover`, not a result
here. -/
theorem converse_from_returning_ends {Input : Type}
    (typed machineTrap sourceTrap : Input → Prop)
    (returning : List (Input → Prop))
    (cover : ∀ i, typed i → ¬ machineTrap i → ∃ e ∈ returning, e i)
    (refute : ∀ e ∈ returning, ∀ i, typed i → e i → ¬ machineTrap i → ¬ sourceTrap i) :
    ∀ i, typed i → sourceTrap i → machineTrap i := by
  intro i hi traps
  apply Classical.byContradiction
  intro returns
  obtain ⟨e, he, holds⟩ := cover i hi returns
  exact refute e he i hi holds returns traps

/-- A conjunction that does not hold is a guard of its own: where every
conjunct but the last holds, the last does not. A summarized callee's trap
is its path and its condition; a machine that did not trap passed it. -/
theorem denied_conjunction_is_guard (path fired : Prop) (denied : ¬ (path ∧ fired)) :
    path → ¬ fired :=
  fun onPath fires => denied ⟨onPath, fires⟩

/-- A conditional with a false arm is its condition's negation and the
other arm: how a status fact `c ? 0 : b` is read for its atomic facts. -/
theorem conditional_false_arm (c b : Prop) [Decidable c] :
    (if c then False else b) ↔ (¬ c ∧ b) := by
  by_cases h : c <;> simp [h]

/-- Coverage by cases on a condition the source trap's path holds inside a
fact: under the condition and under its negation the path, pruned, implies
the machine trap, so the path does. -/
theorem covered_by_cases (cond path machineTrap : Prop)
    (whenTrue : cond → path → machineTrap)
    (whenFalse : ¬ cond → path → machineTrap) : path → machineTrap := by
  intro onPath
  by_cases h : cond
  · exact whenTrue h onPath
  · exact whenFalse h onPath

/-! ## Unsigned quotients

The facts `asm/arith_abstraction.go` assumes about a quotient it replaces by
an unknown, each a theorem of the naturals; at a width `w` the terms are
below `2 ^ w`, and the scaled products below are below the dividend, so
they do not wrap. That the Go code states exactly these is checked by
`TestArithmeticAbstractionFactsAreTheorems`, not here. -/

theorem quotient_le (a c : Nat) : a / c ≤ a := Nat.div_le_self a c

theorem quotient_lt (a c : Nat) (two : 2 ≤ c) (pos : a ≠ 0) : a / c < a :=
  Nat.div_lt_self (Nat.pos_of_ne_zero pos) two

theorem remainder_lt (a c : Nat) (pos : 0 < c) : a - (a / c) * c < c := by
  have h : a - (a / c) * c = a % c := by
    have := Nat.div_add_mod a c
    rw [Nat.mul_comm] at this
    omega
  rw [h]
  exact Nat.mod_lt a pos

theorem quotient_bound (a c w : Nat) (fits : a < 2 ^ w) : a / c ≤ (2 ^ w - 1) / c :=
  Nat.div_le_div_right (by omega)

/-- A number below a quotient, scaled back, is below the dividend: the
index `mid * 512` under `mid < len / 512`. -/
theorem scaled_below_quotient (x a c : Nat) (below : x < a / c) : x * c < a := by
  cases c with
  | zero => simp at below
  | succ c =>
    have next : (x + 1) * (c + 1) ≤ a :=
      (Nat.le_div_iff_mul_le (Nat.succ_pos c)).mp below
    have expand : (x + 1) * (c + 1) = x * (c + 1) + (c + 1) := Nat.succ_mul x (c + 1)
    omega

theorem scaled_at_most_quotient (x a c : Nat) (atMost : x ≤ a / c) : x * c ≤ a := by
  cases c with
  | zero => simp
  | succ c => exact (Nat.le_div_iff_mul_le (Nat.succ_pos c)).mp atMost

/-- AArch64's `udiv` by a divisor that may be zero: the quotient is at most
the dividend either way, the naturals' `a / 0 = 0` being the machine's. -/
theorem quotient_le_any_divisor (a b : Nat) : a / b ≤ a := Nat.div_le_self a b

/-- One well-typed input on which the source traps and the machine returns
refutes the converse coverage, whatever fact the elision relied on. -/
theorem uncovered_source_trap_refutes {Input : Type}
    (typed sourceTrap machineTrap : Input → Prop)
    (witness : Input) (wellTyped : typed witness)
    (traps : sourceTrap witness) (machineReturns : ¬ machineTrap witness) :
    ¬ (∀ i, typed i → sourceTrap i → machineTrap i) :=
  fun coveredBack => machineReturns (coveredBack witness wellTyped traps)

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

/-- The converse phase obligations of one coupled iteration: a source
header trap is a machine header trap, and under the source continue
condition a source body trap is a machine header or body trap. With them a
machine-safe iteration is a source-safe one. -/
theorem admit_loop_iteration_back {State : Type}
    (reached continues machineHeader machineBody : State → Prop)
    (collectedHeader collectedBody sourceHeader sourceBody : State → Prop)
    (headerComplete : ∀ s, reached s → sourceHeader s → collectedHeader s)
    (bodyComplete : ∀ s, reached s → continues s → sourceBody s → collectedBody s)
    (headerBack : ∀ s, reached s → collectedHeader s → machineHeader s)
    (bodyBack : ∀ s, reached s → continues s → collectedBody s →
      machineHeader s ∨ machineBody s) :
    ∀ s, reached s → ¬ machineHeader s →
      ¬ sourceHeader s ∧
        (continues s → ¬ machineBody s → ¬ sourceBody s) := by
  intro s hr noHeader
  constructor
  · intro traps
    exact noHeader (headerBack s hr (headerComplete s hr traps))
  · intro hc noBody traps
    cases bodyBack s hr hc (bodyComplete s hr hc traps) with
    | inl header => exact noHeader header
    | inr body => exact noBody body

/-- With both phase directions, the source and the machine are trap-free on
exactly the same finite prefixes of the coupled trajectory: the first
iteration in which one side traps is the first in which the other does.
This is `admit_loop_prefix` used once in each direction. Termination and
the soundness of the coupling remain separate obligations. -/
theorem admit_loop_prefix_two_way {State : Type}
    (reached continues machineHeader machineBody sourceHeader sourceBody : State → Prop)
    (next : State → State)
    (reachStep : ∀ s, reached s → continues s → reached (next s))
    (phases : ∀ s, reached s → ¬ sourceHeader s →
      ¬ machineHeader s ∧ (continues s → ¬ sourceBody s → ¬ machineBody s))
    (phasesBack : ∀ s, reached s → ¬ machineHeader s →
      ¬ sourceHeader s ∧ (continues s → ¬ machineBody s → ¬ sourceBody s)) :
    ∀ n s, reached s →
      (LoopTrapFree sourceHeader sourceBody continues next n s ↔
        LoopTrapFree machineHeader machineBody continues next n s) :=
  fun n s hr =>
    ⟨admit_loop_prefix reached continues machineHeader machineBody sourceHeader sourceBody
        next reachStep phases n s hr,
      admit_loop_prefix reached continues sourceHeader sourceBody machineHeader machineBody
        next reachStep phasesBack n s hr⟩

/-- The mirror of `admit_extra_machine_entry`: a rotated machine loop is
entered only where its first test passes, so the source evaluates a header
on the zero-trip entry the machine loop never reaches. A machine-safe
prefix transfers to the source only if that header is total there (or the
machine traps around the loop on the same inputs, which makes the entry
unreachable for a machine that does not trap). -/
theorem admit_extra_source_entry {State : Type}
    (sourceReached machineReached continues machineHeader machineBody sourceHeader sourceBody : State → Prop)
    (next : State → State)
    (extraStops : ∀ s, sourceReached s → ¬ machineReached s → ¬ continues s)
    (extraHeader : ∀ s, sourceReached s → ¬ machineReached s → ¬ sourceHeader s)
    (both : ∀ n s, sourceReached s → machineReached s →
      LoopTrapFree machineHeader machineBody continues next n s →
      LoopTrapFree sourceHeader sourceBody continues next n s) :
    ∀ n s, sourceReached s →
      (machineReached s → LoopTrapFree machineHeader machineBody continues next n s) →
      LoopTrapFree sourceHeader sourceBody continues next n s :=
  admit_extra_machine_entry machineReached sourceReached continues sourceHeader sourceBody
    machineHeader machineBody next extraStops extraHeader both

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
