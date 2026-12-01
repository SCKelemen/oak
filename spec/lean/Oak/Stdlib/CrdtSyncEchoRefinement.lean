import Oak.Stdlib.CrdtSyncSendRefinement
import Oak.Stdlib.CrdtSyncReceiveStateRefinement

/-!
# Oak.Stdlib.CrdtSyncEchoRefinement — echoes: what the public functions add

`stdlib/crdt_sync.oak` sends a neighbor no change that neighbor sent
(section 15.12 of `docs/spec/106-crdt.md`). The functions the other
`CrdtSync*` modules are about are now the inner ones, `sync_send_changes`
and `sync_receive_changes`; the public `sync_send` and `sync_receive` add
the echo around them. This module says, over the extraction, exactly what
they add, so that every theorem about the inner functions is a theorem
about the public ones wherever the echo is not in play.

* `sync_echo_same`, `sync_echo_extends`, `sync_echo_replaces`: the three
  cases of `sync_echo`.
* `sync_send_in_echo`: with the counter inside the echo, `sync_send` is
  `sync_echo_put` for `[acked, echo.hi)` and reads neither the log nor the
  state.
* `sync_send_below_echo`: with the counter below the echo and inside the
  log, `sync_send` is `sync_send_changes` on the log cut at the echo's
  start.
* `sync_send_plain`: in every other case `sync_send` is
  `sync_send_changes`; `sync_send_no_echo` and `sync_send_past_echo` are
  the two cases a caller meets: an empty echo, and a neighbor that has
  acknowledged it.
* `sync_receive_not_echo`: on bytes whose type is not the echo's,
  `sync_receive` is `sync_receive_changes` (`enc_open_other`); so it is on
  every deltas and state message.
* `sync_receive_echo`: on bytes with the echo's header, `sync_receive`
  returns every array as given, and a receipt, if any, with the count and
  the log as given, `seen` not lowered, and `seen` as given when refused.
  An echo message changes neither the state nor the log.
* `sync_echo_get_addressee`: an echo message is accepted only by the
  replica it names (the first integer after the header is `actor`).
* The same six statements for sequences (`seq_sync_send`,
  `seq_sync_receive`).

Not here: that the bytes `sync_echo_put` writes are read back by
`sync_echo_get` as the interval written (the LEB128 round trip, three
times; `examples/crdt/sync_test.oak` checks the bytes of section 15.12),
and the protocol statement that skipping an echoed interval leaves the
receiver holding everything the sender held, which is an argument about
all executions (section 15.12; `compiler/e2e_stdlib_crdt_sync_test.go`).

Every theorem here rests on `propext`, `Classical.choice` and `Quot.sound`
only.
-/

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

namespace Oak.Stdlib.Crdt.SyncRefinement

open Oak.Stdlib.Crdt.MergeRefinement
open Oak.Stdlib.Crdt.MutatorRefinement
open Oak.Stdlib.Crdt.VarintRefinement

variable {dst : Array UInt8} {entries : Array Dotted} {vv : Array UInt64} {fuel : Nat}

/-! ## `sync_echo` -/

/-- A receive that numbered nothing leaves the echo as it was. -/
theorem sync_echo_same (echo : SyncEcho) (before after : SyncLog) (h : after.next = before.next) :
    sync_echo echo before after fuel = some echo := by
  unfold sync_echo
  simp only [h, beq_self_eq_true, ↓reduceIte, Option.pure_def]

/-- A run that starts where a non-empty echo ends extends it. -/
theorem sync_echo_extends (echo : SyncEcho) (before after : SyncLog) (h : after.next ≠ before.next)
    (hne : echo.lo < echo.hi) (hadj : echo.hi = before.next) :
    sync_echo echo before after fuel = some ⟨echo.lo, after.next⟩ := by
  unfold sync_echo
  have h0 : (after.next == before.next) = false := beq_eq_false_iff_ne.mpr h
  have hc : (decide (echo.lo < echo.hi) && (echo.hi == before.next)) = true := by
    rw [Bool.and_eq_true]
    exact ⟨decide_eq_true hne, beq_iff_eq.mpr hadj⟩
  simp only [h0, hc, Bool.false_eq_true, ↓reduceIte, Option.pure_def]

/-- Any other run replaces the echo. -/
theorem sync_echo_replaces (echo : SyncEcho) (before after : SyncLog) (h : after.next ≠ before.next)
    (hno : ¬ (echo.lo < echo.hi ∧ echo.hi = before.next)) :
    sync_echo echo before after fuel = some ⟨before.next, after.next⟩ := by
  unfold sync_echo
  have hc : (decide (echo.lo < echo.hi) && (echo.hi == before.next)) = false := by
    rw [Bool.and_eq_false_iff]
    by_cases h1 : echo.lo < echo.hi
    · right
      rw [beq_eq_false_iff_ne]
      exact fun h2 => hno ⟨h1, h2⟩
    · left
      exact decide_eq_false h1
  have h0 : (after.next == before.next) = false := beq_eq_false_iff_ne.mpr h
  simp only [h0, hc, Bool.false_eq_true, ↓reduceIte, Option.pure_def]

/-! ## `sync_send` -/

/-- The counter is inside the echo, and the echo is this log's. -/
def InEcho (log : SyncLog) (acked : UInt64) (echo : SyncEcho) : Prop :=
  echo.lo ≤ acked ∧ acked < echo.hi ∧ echo.hi ≤ log.next

/-- The counter is below the echo and inside the log. -/
def BelowEcho (log : SyncLog) (acked : UInt64) (echo : SyncEcho) : Prop :=
  log.base ≤ acked ∧ acked < echo.lo ∧ echo.lo < echo.hi ∧ echo.hi ≤ log.next

instance (log : SyncLog) (acked : UInt64) (echo : SyncEcho) : Decidable (InEcho log acked echo) := by
  unfold InEcho; infer_instance

instance (log : SyncLog) (acked : UInt64) (echo : SyncEcho) : Decidable (BelowEcho log acked echo) := by
  unfold BelowEcho; infer_instance

theorem inEcho_decide (log : SyncLog) (acked : UInt64) (echo : SyncEcho) :
    (decide (echo.lo ≤ acked) && decide (acked < echo.hi) && decide (echo.hi ≤ log.next)) =
      decide (InEcho log acked echo) := by
  unfold InEcho
  by_cases h1 : echo.lo ≤ acked <;> by_cases h2 : acked < echo.hi <;> by_cases h3 : echo.hi ≤ log.next <;>
    simp [h1, h2, h3]

theorem belowEcho_decide (log : SyncLog) (acked : UInt64) (echo : SyncEcho) :
    (decide (log.base ≤ acked) && decide (acked < echo.lo) && decide (echo.lo < echo.hi) &&
      decide (echo.hi ≤ log.next)) = decide (BelowEcho log acked echo) := by
  unfold BelowEcho
  by_cases h1 : log.base ≤ acked <;> by_cases h2 : acked < echo.lo <;> by_cases h3 : echo.lo < echo.hi <;>
    by_cases h4 : echo.hi ≤ log.next <;> simp [h1, h2, h3, h4]

/-- **Inside the echo, the message is the echo message** for
`[acked, echo.hi)`, addressed to `to`: nothing of the log or the state is
read. -/
theorem sync_send_in_echo (slots : Array SyncSlot) (log : SyncLog) (to : UInt32) (acked : UInt64)
    (echo : SyncEcho) (heq : log.slots = slots.size.toUInt32) (h : InEcho log acked echo) :
    sync_send dst slots log to acked echo entries vv fuel = sync_echo_put dst ENC_SYNC_ECHO to acked echo.hi fuel := by
  unfold sync_send
  have hc : (log.slots != slots.size.toUInt32) = false := by rw [heq]; simp
  simp only [hc, inEcho_decide, h, decide_true, Bool.false_eq_true, ↓reduceIte, Option.pure_def,
    Option.bind_eq_bind]
  cases sync_echo_put dst ENC_SYNC_ECHO to acked echo.hi fuel with
  | none => rfl
  | some p => rfl

/-- **Below the echo, the message is what `sync_send_changes` writes for
the log cut at the echo's start**: the slots below the first one numbered
`echo.lo`, under a log whose `next` is `echo.lo`. -/
theorem sync_send_below_echo (slots : Array SyncSlot) (log : SyncLog) (to : UInt32) (acked : UInt64)
    (echo : SyncEcho) (heq : log.slots = slots.size.toUInt32) (h : BelowEcho log acked echo) :
    sync_send dst slots log to acked echo entries vv fuel =
      (sync_lower slots echo.lo fuel).bind fun cut =>
        sync_send_changes dst (slots.extract 0 cut.toNat) ⟨echo.lo, log.base, cut⟩ acked entries vv fuel := by
  unfold sync_send
  have hc : (log.slots != slots.size.toUInt32) = false := by rw [heq]; simp
  have hin : ¬ InEcho log acked echo := by
    intro hi
    have h1 := hi.1
    have h2 := h.2.1
    rw [UInt64.le_iff_toNat_le] at h1
    rw [UInt64.lt_iff_toNat_lt] at h2
    omega
  simp only [hc, inEcho_decide, belowEcho_decide, hin, h, decide_true, decide_false, Bool.false_eq_true,
    ↓reduceIte, Option.pure_def, Option.bind_eq_bind]
  cases sync_lower slots echo.lo fuel with
  | none => rfl
  | some cut =>
    simp only [Option.bind_some, show (0 : UInt32).toNat = 0 from rfl]
    cases sync_send_changes dst (slots.extract 0 cut.toNat) ⟨echo.lo, log.base, cut⟩ acked entries vv fuel with
    | none => rfl
    | some p => rfl

/-- **Everywhere else `sync_send` is `sync_send_changes`**: the echo adds
nothing when the counter is neither inside it nor below it within the log. -/
theorem sync_send_plain (slots : Array SyncSlot) (log : SyncLog) (to : UInt32) (acked : UInt64) (echo : SyncEcho)
    (hin : ¬ InEcho log acked echo) (hbelow : ¬ BelowEcho log acked echo) :
    sync_send dst slots log to acked echo entries vv fuel = sync_send_changes dst slots log acked entries vv fuel := by
  unfold sync_send
  by_cases hne : log.slots = slots.size.toUInt32
  · have hc : (log.slots != slots.size.toUInt32) = false := by rw [hne]; simp
    simp only [hc, inEcho_decide, belowEcho_decide, hin, hbelow, decide_false, Bool.false_eq_true, ↓reduceIte,
      Option.pure_def, Option.bind_eq_bind]
    cases sync_send_changes dst slots log acked entries vv fuel with
    | none => rfl
    | some p => rfl
  · unfold sync_send_changes
    simp only [bne_iff_ne.mpr hne, ↓reduceIte, Option.pure_def, Option.bind_eq_bind, Option.bind_some]

/-- An empty echo, which is what a replica starts with, adds nothing. -/
theorem sync_send_no_echo (slots : Array SyncSlot) (log : SyncLog) (to : UInt32) (acked : UInt64) (echo : SyncEcho)
    (hempty : echo.hi ≤ echo.lo) :
    sync_send dst slots log to acked echo entries vv fuel = sync_send_changes dst slots log acked entries vv fuel := by
  rw [UInt64.le_iff_toNat_le] at hempty
  refine sync_send_plain slots log to acked echo (fun h => ?_) (fun h => ?_)
  · have h1 := h.1
    have h2 := h.2.1
    rw [UInt64.le_iff_toNat_le] at h1
    rw [UInt64.lt_iff_toNat_lt] at h2
    omega
  · have h3 := h.2.2.1
    rw [UInt64.lt_iff_toNat_lt] at h3
    omega

/-- A neighbor that has acknowledged the echo is past it. -/
theorem sync_send_past_echo (slots : Array SyncSlot) (log : SyncLog) (to : UInt32) (acked : UInt64) (echo : SyncEcho)
    (hpast : echo.hi ≤ acked) :
    sync_send dst slots log to acked echo entries vv fuel = sync_send_changes dst slots log acked entries vv fuel := by
  rw [UInt64.le_iff_toNat_le] at hpast
  refine sync_send_plain slots log to acked echo (fun h => ?_) (fun h => ?_)
  · have h2 := h.2.1
    rw [UInt64.lt_iff_toNat_lt] at h2
    omega
  · have h2 := h.2.1
    have h3 := h.2.2.1
    rw [UInt64.lt_iff_toNat_lt] at h2 h3
    omega

/-! ## `sync_receive` -/

/-- Bytes whose second byte is not `tag` do not open as a message of type
`tag`. -/
theorem enc_open_other (src : Array UInt8) (tag : UInt32) (h : (src.getD 1 0).toUInt32 ≠ tag) :
    enc_open src tag fuel = some 0 := by
  unfold enc_open
  have hc : ((src.getD 1 (0 : UInt8)).toUInt32 == tag) = false := beq_eq_false_iff_ne.mpr h
  simp only [hc, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Option.pure_def]

theorem enc_open_some (src : Array UInt8) (tag : UInt32) : ∃ o, enc_open src tag fuel = some o := ⟨_, rfl⟩

/-- **On anything but an echo message `sync_receive` is
`sync_receive_changes`.** -/
theorem sync_receive_not_echo (count : UInt32) (slots : Array SyncSlot) (log : SyncLog) (actor : UInt32)
    (seen : UInt64) (src : Array UInt8) (scratch : Array Dotted) (scratch_vv : Array UInt64)
    (h : enc_open src ENC_SYNC_ECHO fuel = some 0) :
    sync_receive entries count vv slots log actor seen src scratch scratch_vv fuel =
      sync_receive_changes entries count vv slots log seen src scratch scratch_vv fuel := by
  unfold sync_receive
  simp only [h, Option.bind_eq_bind, Option.bind_some, beq_self_eq_true, ↓reduceIte, Option.pure_def]
  cases sync_receive_changes entries count vv slots log seen src scratch scratch_vv fuel with
  | none => rfl
  | some p => rfl

/-- A deltas message (type 10) and a state message (type 11) are not echo
messages. -/
theorem sync_receive_changes_type (count : UInt32) (slots : Array SyncSlot) (log : SyncLog) (actor : UInt32)
    (seen : UInt64) (src : Array UInt8) (scratch : Array Dotted) (scratch_vv : Array UInt64)
    (h : (src.getD 1 0).toUInt32 = ENC_SYNC_DELTAS ∨ (src.getD 1 0).toUInt32 = ENC_SYNC_STATE) :
    sync_receive entries count vv slots log actor seen src scratch scratch_vv fuel =
      sync_receive_changes entries count vv slots log seen src scratch scratch_vv fuel := by
  apply sync_receive_not_echo
  apply enc_open_other
  rcases h with h | h <;> rw [h] <;> decide

/-- What `sync_echo_get` answers when it accepts: refused with `seen` as
given, or not refused with `seen` not lowered. -/
theorem sync_echo_get_ok (src : Array UInt8) (tag actor : UInt32) (seen : UInt64) (got : SyncEchoed)
    (h : sync_echo_get src tag actor seen fuel = some (.Ok got)) :
    (got.refused = true → got.seen = seen) ∧ seen ≤ got.seen := by
  unfold sync_echo_get at h
  obtain ⟨o, ho⟩ := enc_open_some (fuel := fuel) src tag
  simp only [Option.bind_eq_bind, Option.pure_def, ho, Option.bind_some] at h
  cases h1 : enc_get src o fuel with
  | none => rw [h1] at h; simp at h
  | some to =>
    rw [h1] at h
    simp only [Option.bind_some] at h
    cases h2 : enc_get src to.next fuel with
    | none => rw [h2] at h; simp at h
    | some lo =>
      rw [h2] at h
      simp only [Option.bind_some] at h
      cases h3 : enc_get src lo.next fuel with
      | none => rw [h3] at h; simp at h
      | some hi =>
        rw [h3] at h
        simp only [Option.bind_some] at h
        split at h
        · simp at h
        · split at h
          · simp only [Option.some.injEq, Result_SyncEchoed_Error.Ok.injEq] at h
            subst h
            exact ⟨fun _ => rfl, UInt64.le_refl _⟩
          · simp only [max_merge, Option.pure_def, Option.bind_some, Option.some.injEq,
              Result_SyncEchoed_Error.Ok.injEq] at h
            subst h
            refine ⟨fun hr => by simp at hr, ?_⟩
            show seen ≤ if decide (seen < hi.value) then hi.value else seen
            by_cases hlt : seen < hi.value
            · rw [if_pos (decide_eq_true hlt)]
              rw [UInt64.lt_iff_toNat_lt] at hlt
              rw [UInt64.le_iff_toNat_le]
              omega
            · rw [if_neg (by simpa using hlt)]
              exact UInt64.le_refl _

/-- **An echo message is accepted only by the replica it names.** With
enough fuel for the three integers, an accepted message's first integer is
`actor`. -/
theorem sync_echo_get_addressee (src : Array UInt8) (tag actor : UInt32) (seen : UInt64) (got : SyncEchoed)
    (hf : 11 ≤ fuel) (h : sync_echo_get src tag actor seen fuel = some (.Ok got)) (o : UInt32)
    (ho : enc_open src tag fuel = some o) : (getV src o).value = actor.toUInt64 := by
  unfold sync_echo_get at h
  simp only [Option.bind_eq_bind, Option.pure_def, ho, enc_get_eq _ _ fuel hf, Option.bind_some] at h
  split at h
  · simp at h
  · rename_i hc
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, bne_eq_false_iff_eq] at hc
    exact hc.1.1.2

/-- **An echo message changes neither the state nor the log.** On bytes
with the echo's header, `sync_receive` returns every array as given; and
when it returns a receipt, the count and the log are the ones given, `seen`
is not lowered, and a refusal leaves `seen` as given. -/
theorem sync_receive_echo (count : UInt32) (slots : Array SyncSlot) (log : SyncLog) (actor : UInt32)
    (seen : UInt64) (src : Array UInt8) (scratch : Array Dotted) (scratch_vv : Array UInt64) (at_ : UInt32)
    (hopen : enc_open src ENC_SYNC_ECHO fuel = some at_) (hat : at_ ≠ 0)
    (r : Result_SyncReceipt_Error) (e' : Array Dotted) (vv' : Array UInt64) (s' : Array SyncSlot)
    (g' : Array Dotted) (gv' : Array UInt64)
    (h : sync_receive entries count vv slots log actor seen src scratch scratch_vv fuel = some (r, e', vv', s', g', gv')) :
    e' = entries ∧ vv' = vv ∧ s' = slots ∧ g' = scratch ∧ gv' = scratch_vv ∧
      ∀ receipt, r = .Ok receipt →
        receipt.count = count ∧ receipt.log = log ∧ seen ≤ receipt.seen ∧
          (receipt.refused = true → receipt.seen = seen) := by
  unfold sync_receive at h
  have hz : (at_ == 0) = false := beq_eq_false_iff_ne.mpr hat
  simp only [hopen, Option.bind_eq_bind, Option.bind_some, hz, Bool.false_eq_true, ↓reduceIte, Option.pure_def] at h
  cases hg : sync_echo_get src ENC_SYNC_ECHO actor seen fuel with
  | none => rw [hg] at h; simp at h
  | some res =>
    rw [hg] at h
    simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨hr, he, hv, hs, hsc, hsv⟩ := h
    refine ⟨he.symm, hv.symm, hs.symm, hsc.symm, hsv.symm, fun receipt hrec => ?_⟩
    cases res with
    | Err err => rw [← hr] at hrec; simp at hrec
    | Ok got =>
      obtain ⟨g1, g2⟩ := sync_echo_get_ok src ENC_SYNC_ECHO actor seen got hg
      rw [← hr] at hrec
      simp only at hrec
      split at hrec
      · simp at hrec
      · simp only [Result_SyncReceipt_Error.Ok.injEq] at hrec
        subst hrec
        exact ⟨rfl, rfl, g2, g1⟩

/-! ## Sequences -/

variable {nodes : Array SeqNode}

/-- Inside the echo, the message is the sequence echo message. -/
theorem seq_sync_send_in_echo (slots : Array SyncSlot) (log : SyncLog) (to : UInt32) (acked : UInt64)
    (echo : SyncEcho) (heq : log.slots = slots.size.toUInt32) (h : InEcho log acked echo) :
    seq_sync_send dst slots log to acked echo nodes vv fuel =
      sync_echo_put dst ENC_SYNC_SEQ_ECHO to acked echo.hi fuel := by
  unfold seq_sync_send
  have hc : (log.slots != slots.size.toUInt32) = false := by rw [heq]; simp
  simp only [hc, inEcho_decide, h, decide_true, Bool.false_eq_true, ↓reduceIte, Option.pure_def,
    Option.bind_eq_bind]
  cases sync_echo_put dst ENC_SYNC_SEQ_ECHO to acked echo.hi fuel with
  | none => rfl
  | some p => rfl

/-- Below the echo, the message is what `seq_sync_send_changes` writes for
the log cut at the echo's start. -/
theorem seq_sync_send_below_echo (slots : Array SyncSlot) (log : SyncLog) (to : UInt32) (acked : UInt64)
    (echo : SyncEcho) (heq : log.slots = slots.size.toUInt32) (h : BelowEcho log acked echo) :
    seq_sync_send dst slots log to acked echo nodes vv fuel =
      (sync_lower slots echo.lo fuel).bind fun cut =>
        seq_sync_send_changes dst (slots.extract 0 cut.toNat) ⟨echo.lo, log.base, cut⟩ acked nodes vv fuel := by
  unfold seq_sync_send
  have hc : (log.slots != slots.size.toUInt32) = false := by rw [heq]; simp
  have hin : ¬ InEcho log acked echo := by
    intro hi
    have h1 := hi.1
    have h2 := h.2.1
    rw [UInt64.le_iff_toNat_le] at h1
    rw [UInt64.lt_iff_toNat_lt] at h2
    omega
  simp only [hc, inEcho_decide, belowEcho_decide, hin, h, decide_true, decide_false, Bool.false_eq_true,
    ↓reduceIte, Option.pure_def, Option.bind_eq_bind]
  cases sync_lower slots echo.lo fuel with
  | none => rfl
  | some cut =>
    simp only [Option.bind_some, show (0 : UInt32).toNat = 0 from rfl]
    cases seq_sync_send_changes dst (slots.extract 0 cut.toNat) ⟨echo.lo, log.base, cut⟩ acked nodes vv fuel with
    | none => rfl
    | some p => rfl

/-- Everywhere else `seq_sync_send` is `seq_sync_send_changes`, given a log
that is its storage. -/
theorem seq_sync_send_plain (slots : Array SyncSlot) (log : SyncLog) (to : UInt32) (acked : UInt64)
    (echo : SyncEcho) (heq : log.slots = slots.size.toUInt32) (hin : ¬ InEcho log acked echo)
    (hbelow : ¬ BelowEcho log acked echo) :
    seq_sync_send dst slots log to acked echo nodes vv fuel =
      seq_sync_send_changes dst slots log acked nodes vv fuel := by
  unfold seq_sync_send
  have hc : (log.slots != slots.size.toUInt32) = false := by rw [heq]; simp
  simp only [hc, inEcho_decide, belowEcho_decide, hin, hbelow, decide_false, Bool.false_eq_true, ↓reduceIte,
    Option.pure_def, Option.bind_eq_bind]
  cases seq_sync_send_changes dst slots log acked nodes vv fuel with
  | none => rfl
  | some p => rfl

/-- On anything but a sequence echo message `seq_sync_receive` is
`seq_sync_receive_changes`. -/
theorem seq_sync_receive_not_echo (count : UInt32) (index : Array UInt32) (slots : Array SyncSlot) (log : SyncLog)
    (actor : UInt32) (seen : UInt64) (src : Array UInt8) (scratch : Array SeqNode) (scratch_vv : Array UInt64)
    (words : Array UInt32) (h : enc_open src ENC_SYNC_SEQ_ECHO fuel = some 0) :
    seq_sync_receive nodes count vv index slots log actor seen src scratch scratch_vv words fuel =
      seq_sync_receive_changes nodes count vv index slots log seen src scratch scratch_vv words fuel := by
  unfold seq_sync_receive
  simp only [h, Option.bind_eq_bind, Option.bind_some, beq_self_eq_true, ↓reduceIte, Option.pure_def]
  cases seq_sync_receive_changes nodes count vv index slots log seen src scratch scratch_vv words fuel with
  | none => rfl
  | some p => rfl

end Oak.Stdlib.Crdt.SyncRefinement
