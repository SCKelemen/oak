import Oak.Stdlib.CrdtSyncRefinement

/-!
# Oak.Stdlib.CrdtSyncReceiveRefinement — acknowledgements and the guard

Continues `CrdtSyncRefinement.lean` over the same extraction
(`stdlib/crdt_sync.oak`), for every input and every fuel.

* `sync_ack_spec`: an accepted acknowledgement carries a number within
  `log.next`; the new counter is that number when the neighbor refused,
  and the greater of the old counter and the number otherwise.
  `sync_ack_advances`: an acknowledgement that is not a refusal only
  advances the counter. `sync_ack_bounded`: a counter within `log.next`
  stays within it. `sync_ack_refusal_lowers`: a refusal can lower it.
* The causal-delivery guard, in terms of the header `sync_scan` returns:
  `sync_receive_malformed` (a message the scan rejects is rejected with
  that error, nothing written), `sync_receive_refuses` (an interval that
  starts after `seen` is refused, nothing written), `sync_receive_duplicate`
  (a message at or below `seen` changes nothing), and
  `sync_receive_refused_iff` (a successful call says `refused` exactly when
  the message starts after `seen`: `Refuses` of `CausalSync.tla`).
* `sync_receive_seen`: `seen` only advances, and never past the message.
* `sync_receive_state_refines`: a full-state message keeps the invariant
  of the log; the log is unchanged or cut at `next + 1`.

`CrdtSyncRelogRefinement.lean` continues with `sync_relog` and the
invariant across every outcome of `sync_receive_changes`. Not proved: that the
bytes `sync_send_changes` writes are a message `sync_scan` accepts, and what
`sync_apply` and `sync_join` store.
-/

set_option maxRecDepth 8000

namespace Oak.Stdlib.Crdt.SyncRefinement

open Oak.Stdlib.Crdt.MergeRefinement
open Oak.Stdlib.Crdt.MutatorRefinement

/-! ## `sync_ack` -/

/-- **What `sync_ack` returns.** An accepted acknowledgement carries a
number `n` within `log.next`; the new counter is `n` itself when the
neighbor refused a message, and the greater of the old counter and `n`
otherwise. No hypothesis on the bytes. -/
theorem sync_ack_spec (log : SyncLog) (acked : UInt64) (src : Array UInt8) (fuel : Nat) (a : SyncAcked)
    (h : sync_ack log acked src fuel = some (.Ok a)) :
    ∃ n : UInt64, n ≤ log.next ∧
      (a = ⟨n, true⟩ ∨ a = ⟨if acked < n then n else acked, false⟩) := by
  unfold sync_ack at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨r1, _, n, _, h3⟩ := h
  split at h3
  · simp at h3
  · rename_i hc
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hc
    have hn : n.value ≤ log.next := by
      have := hc.2
      rw [UInt64.le_iff_toNat_le]
      have h' : ¬ log.next.toNat < n.value.toNat := fun hh => this (UInt64.lt_iff_toNat_lt.mpr hh)
      omega
    refine ⟨n.value, hn, ?_⟩
    split at h3
    · simp only [Option.pure_def, Option.some.injEq, Result_SyncAcked_Error.Ok.injEq] at h3
      exact Or.inl h3.symm
    · simp only [max_merge, Option.pure_def, Option.bind_some, Option.some.injEq,
        Result_SyncAcked_Error.Ok.injEq] at h3
      refine Or.inr ?_
      rw [← h3]
      by_cases hlt : acked < n.value <;> simp [hlt]

/-- **An acknowledgement that is not a refusal only advances the counter.** -/
theorem sync_ack_advances (log : SyncLog) (acked : UInt64) (src : Array UInt8) (fuel : Nat) (a : SyncAcked)
    (h : sync_ack log acked src fuel = some (.Ok a)) (hr : a.refused = false) : acked ≤ a.acked := by
  obtain ⟨n, _, rfl | rfl⟩ := sync_ack_spec log acked src fuel a h
  · simp at hr
  · show acked ≤ if acked < n then n else acked
    by_cases hlt : acked < n
    · rw [if_pos hlt, UInt64.le_iff_toNat_le]
      rw [UInt64.lt_iff_toNat_lt] at hlt
      omega
    · rw [if_neg hlt, UInt64.le_iff_toNat_le]
      omega

/-- **A counter within `log.next` stays within it.** -/
theorem sync_ack_bounded (log : SyncLog) (acked : UInt64) (src : Array UInt8) (fuel : Nat) (a : SyncAcked)
    (h : sync_ack log acked src fuel = some (.Ok a)) (hb : acked ≤ log.next) : a.acked ≤ log.next := by
  obtain ⟨n, hn, rfl | rfl⟩ := sync_ack_spec log acked src fuel a h
  · exact hn
  · show (if acked < n then n else acked) ≤ log.next
    by_cases hlt : acked < n
    · rw [if_pos hlt]; exact hn
    · rw [if_neg hlt]; exact hb

/-- **A refusal moves the counter back.** The counter 5 and the
acknowledgement `01 0C 03 01` (the neighbor refused and is at 3) give the
counter 3: "acknowledgements only advance" holds for acknowledgements that
are not refusals (`sync_ack_advances`), not for `sync_ack`. -/
theorem sync_ack_refusal_lowers :
    sync_ack ⟨5, 0, 0⟩ 5 #[1, 12, 3, 1] 10 = some (.Ok ⟨3, true⟩) := by decide +kernel

/-! ## The causal-delivery guard of `sync_receive_changes` -/

section Receive

variable (entries : Array Dotted) (count : UInt32) (vv : Array UInt64) (slots : Array SyncSlot)
  (log : SyncLog) (seen : UInt64) (src : Array UInt8) (scratch : Array Dotted) (scratch_vv : Array UInt64)
  (fuel : Nat) (head : SyncHead)

/-- A message `sync_scan` rejects is rejected with its error, and nothing
is written. -/
theorem sync_receive_malformed (e : Error) (hs : sync_scan src vv.size.toUInt32 fuel = some (.Err e)) :
    sync_receive_changes entries count vv slots log seen src scratch scratch_vv fuel =
      some (.Err e, entries, vv, slots, scratch, scratch_vv) := by
  unfold sync_receive_changes
  simp [hs]

/-- **The guard: an interval that starts after `seen` is refused.** The
receipt carries the count, the log and `seen` as given, with `refused`
set, and nothing is written (`Refuses` of `CausalSync.tla`). -/
theorem sync_receive_refuses (hs : sync_scan src vv.size.toUInt32 fuel = some (.Ok head))
    (hshape : (decide (count > entries.size.toUInt32) || decide (log.slots > slots.size.toUInt32)) = false)
    (hlo : head.lo > seen) :
    sync_receive_changes entries count vv slots log seen src scratch scratch_vv fuel =
      some (.Ok ⟨count, log, seen, true⟩, entries, vv, slots, scratch, scratch_vv) := by
  unfold sync_receive_changes
  simp [hs, hshape, hlo]

/-- **A message wholly at or below `seen` is a duplicate**: the receipt
carries the count, the log and `seen` as given, and nothing is written. -/
theorem sync_receive_duplicate (hs : sync_scan src vv.size.toUInt32 fuel = some (.Ok head))
    (hshape : (decide (count > entries.size.toUInt32) || decide (log.slots > slots.size.toUInt32)) = false)
    (hlo : ¬ head.lo > seen) (hhi : head.hi ≤ seen) :
    sync_receive_changes entries count vv slots log seen src scratch scratch_vv fuel =
      some (.Ok ⟨count, log, seen, false⟩, entries, vv, slots, scratch, scratch_vv) := by
  unfold sync_receive_changes
  simp [hs, hshape, hlo, hhi]

theorem receive_deltas_not_refused (size : UInt32) (rc : SyncReceipt) (out : Array Dotted)
    (out_vv : Array UInt64) (out_slots : Array SyncSlot)
    (h : sync_receive_deltas entries size vv slots log seen src head fuel =
      some (.Ok rc, out, out_vv, out_slots)) : rc.refused = false := by
  unfold sync_receive_deltas at h
  simp only [Option.bind_eq_bind] at h
  rcases Option.bind_eq_some_iff.mp h with ⟨p, _, h2⟩
  cases hf : sync_fits entries size vv src p.1 fuel with
  | none => simp [hf] at h2
  | some q =>
    obtain ⟨fits, mid, mid_vv⟩ := q
    simp [hf] at h2
    cases fits
    · simp at h2
    · simp [Option.bind_eq_some_iff] at h2
      obtain ⟨a, a1, a2, a3, ⟨_, _, _, _, _, _, _, _, _, _, hok, _⟩, ha, _⟩ := h2
      subst ha
      simp at hok
      rw [← hok]

theorem receive_state_not_refused (size : UInt32) (rc : SyncReceipt) (out : Array Dotted)
    (out_vv : Array UInt64) (out_scratch : Array Dotted) (out_scratch_vv : Array UInt64)
    (h : sync_receive_state entries size vv log src head scratch scratch_vv fuel =
      some (.Ok rc, out, out_vv, out_scratch, out_scratch_vv)) : rc.refused = false := by
  unfold sync_receive_state at h
  simp only [Option.bind_eq_bind] at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · simp [Option.bind_eq_some_iff] at h
      obtain ⟨a, a1, a2, a3, b, ⟨a4, a5, a6, _, a7, a8, a9, a10, b1, hj, hif⟩, ha, h1, h2, _, _⟩ := h
      subst ha
      split at hif
      · simp at hif
      · simp [Option.bind_eq_some_iff] at hif
        obtain ⟨_, _, _, _, _, _, hok, _⟩ := hif
        rw [← hok]

/-- **`sync_receive_changes` refuses exactly the intervals that start after
`seen`.** Whatever a successful call returns, its receipt says `refused`
if and only if the scanned message's `lo` is above `seen`. A full state
has `lo = 0` and is never refused. -/
theorem sync_receive_refused_iff (hs : sync_scan src vv.size.toUInt32 fuel = some (.Ok head))
    (rc : SyncReceipt) (out : Array Dotted) (out_vv : Array UInt64) (out_slots : Array SyncSlot)
    (out_scratch : Array Dotted) (out_scratch_vv : Array UInt64)
    (h : sync_receive_changes entries count vv slots log seen src scratch scratch_vv fuel =
      some (.Ok rc, out, out_vv, out_slots, out_scratch, out_scratch_vv)) :
    rc.refused = true ↔ head.lo > seen := by
  unfold sync_receive_changes at h
  simp only [Option.bind_eq_bind, hs, Option.bind_some] at h
  split at h
  · simp at h
  · split at h
    · rename_i hlo
      simp at h
      rw [← h.1]
      simpa using hlo
    · rename_i hlo
      have hlo' : ¬ head.lo > seen := by simpa using hlo
      split at h
      · simp at h
        rw [← h.1]
        simpa using hlo'
      · split at h
        · simp at h
        · split at h
          · cases hst : sync_receive_state entries count vv log src head scratch scratch_vv fuel with
            | none => simp [hst] at h
            | some p =>
              obtain ⟨r, o, ov, os, osv⟩ := p
              simp [hst] at h
              obtain ⟨hr, _⟩ := h
              subst hr
              have := receive_state_not_refused entries vv log src scratch scratch_vv fuel head count rc
                o ov os osv hst
              simp [this, hlo']
          · cases hst : sync_receive_deltas entries count vv slots log seen src head fuel with
            | none => simp [hst] at h
            | some p =>
              obtain ⟨r, o, ov, os⟩ := p
              simp [hst] at h
              obtain ⟨hr, _⟩ := h
              subst hr
              have := receive_deltas_not_refused entries vv slots log seen src fuel head count rc o ov os hst
              simp [this, hlo']

end Receive

/-! ## What a successful `sync_receive_changes` returns -/

theorem receive_loop1 (seen : UInt64) (src : Array UInt8) (fuel : Nat) :
    ∀ (at_ : UInt32) (seq : UInt64) (at' : UInt32) (seq' : UInt64), seq ≤ seen →
    sync_receive_deltas.loop1 seen src at_ seq fuel = some (at', seq') → seq' = seen := by
  induction fuel with
  | zero => intro at_ seq at' seq' _ h; simp [sync_receive_deltas.loop1] at h
  | succ fuel ih =>
    intro at_ seq at' seq' hle h
    unfold sync_receive_deltas.loop1 at h
    by_cases hlt : seq < seen
    · simp only [hlt, decide_true, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨r1, _, h⟩ := h
      refine ih r1 (seq + 1) at' seq' ?_ h
      rw [UInt64.lt_iff_toNat_lt] at hlt
      have := seen.toNat_lt
      rw [UInt64.le_iff_toNat_le, toNat_succ64 seq (by omega)]
      omega
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, Option.pure_def, Option.some.injEq,
        Prod.mk.injEq] at h
      rw [← h.2]
      apply UInt64.toNat.inj
      rw [UInt64.le_iff_toNat_le] at hle
      rw [UInt64.lt_iff_toNat_lt] at hlt
      omega

theorem receive_loop2 (src : Array UInt8) (head : SyncHead) (fuel : Nat) :
    ∀ (entries : Array Dotted) (vv : Array UInt64) (slots : Array SyncSlot) (at_ : UInt32) (seq : UInt64)
      (count : UInt32) (grown : SyncLog) (more : Bool) (res : Array Dotted × Array UInt64 × Array SyncSlot ×
        UInt32 × UInt64 × UInt32 × SyncLog × Bool), seq ≤ head.hi →
    sync_receive_deltas.loop2 entries vv slots src head at_ seq count grown more fuel = some res →
    seq ≤ res.2.2.2.2.1 ∧ res.2.2.2.2.1 ≤ head.hi := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ h; simp [sync_receive_deltas.loop2] at h
  | succ fuel ih =>
    intro entries vv slots at_ seq count grown more res hle h
    unfold sync_receive_deltas.loop2 at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨r4, e1, v1⟩, _, ⟨e2, v2, s2, at2, seq2, c2, g2, m2⟩, hstep, hrec⟩ := h
      have hseq2 : seq2 = seq ∨ seq2 = seq + 1 := by
        cases r4 with
        | false =>
          simp at hstep
          exact Or.inl hstep.2.2.2.2.1.symm
        | true =>
          simp [Option.bind_eq_some_iff] at hstep
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hs, _⟩ := hstep
          exact Or.inr hs.symm
      have hle2 : seq2 ≤ head.hi := by
        rcases hseq2 with rfl | rfl
        · exact hle
        · have hlt := hc.2
          rw [UInt64.lt_iff_toNat_lt] at hlt
          have := head.hi.toNat_lt
          rw [UInt64.le_iff_toNat_le, toNat_succ64 seq (by omega)]
          omega
      have hres := ih e2 v2 s2 at2 seq2 c2 g2 m2 res hle2 hrec
      refine ⟨?_, hres.2⟩
      have h1 := hres.1
      rw [UInt64.le_iff_toNat_le] at h1 ⊢
      rcases hseq2 with rfl | rfl
      · exact h1
      · have hlt := hc.2
        rw [UInt64.lt_iff_toNat_lt] at hlt
        have := head.hi.toNat_lt
        rw [toNat_succ64 seq (by omega)] at h1
        omega
    · simp only [Option.pure_def, Option.some.injEq] at h
      subst h
      exact ⟨by show seq ≤ seq; rw [UInt64.le_iff_toNat_le]; omega, hle⟩

theorem receive_deltas_seen (entries : Array Dotted) (size : UInt32) (vv : Array UInt64)
    (slots : Array SyncSlot) (log : SyncLog) (seen : UInt64) (src : Array UInt8) (head : SyncHead)
    (fuel : Nat) (rc : SyncReceipt) (out : Array Dotted) (out_vv : Array UInt64) (out_slots : Array SyncSlot)
    (hlo : head.lo ≤ seen) (hhi : seen ≤ head.hi)
    (h : sync_receive_deltas entries size vv slots log seen src head fuel =
      some (.Ok rc, out, out_vv, out_slots)) : seen ≤ rc.seen ∧ rc.seen ≤ head.hi := by
  unfold sync_receive_deltas at h
  simp only [Option.bind_eq_bind] at h
  rcases Option.bind_eq_some_iff.mp h with ⟨p, hp, h2⟩
  have hseq := receive_loop1 seen src fuel head.at_ head.lo p.1 p.2 hlo hp
  cases hf : sync_fits entries size vv src p.1 fuel with
  | none => simp [hf] at h2
  | some q =>
    obtain ⟨fits, mid, mid_vv⟩ := q
    simp [hf] at h2
    cases fits
    · simp at h2
    · simp [Option.bind_eq_some_iff] at h2
      obtain ⟨a, a1, a2, a3, ⟨a4, b, a5, a6, a7, a8, a9, a10, a11, hloop, hok, _⟩, ha, _⟩ := h2
      subst ha
      simp at hok
      subst hok
      have hle : p.2 ≤ head.hi := by rw [hseq]; exact hhi
      show seen ≤ a9 ∧ a9 ≤ head.hi
      rcases hloop with hl | hl
      · have := receive_loop2 src head fuel _ _ _ _ _ _ _ _ _ hle hl
        rw [hseq] at this
        exact this
      · have := receive_loop2 src head fuel _ _ _ _ _ _ _ _ _ hle hl
        rw [hseq] at this
        exact this

/-- A full state that is applied: `seen` becomes the message's `hi`, and
the log is the one given or is cut at `next + 1`. -/
theorem receive_state_ok (entries : Array Dotted) (size : UInt32) (vv : Array UInt64) (log : SyncLog)
    (src : Array UInt8) (head : SyncHead) (scratch : Array Dotted) (scratch_vv : Array UInt64) (fuel : Nat)
    (rc : SyncReceipt) (out : Array Dotted) (out_vv : Array UInt64) (out_scratch : Array Dotted)
    (out_scratch_vv : Array UInt64)
    (h : sync_receive_state entries size vv log src head scratch scratch_vv fuel =
      some (.Ok rc, out, out_vv, out_scratch, out_scratch_vv)) :
    rc.seen = head.hi ∧ (rc.log = log ∨ rc.log = ⟨log.next + 1, log.next + 1, 0⟩) := by
  unfold sync_receive_state at h
  simp only [Option.bind_eq_bind] at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · simp [Option.bind_eq_some_iff] at h
      obtain ⟨a, a1, a2, a3, b, ⟨a4, a5, a6, _, a7, a8, a9, a10, b1, hj, hif⟩, ha, h1, h2, _, _⟩ := h
      subst ha
      split at hif
      · simp at hif
      · simp [Option.bind_eq_some_iff] at hif
        obtain ⟨_, _, _, _, _, _, hok, _⟩ := hif
        rw [← hok]
        refine ⟨rfl, ?_⟩
        show (if _ then _ else _) = log ∨ (if _ then _ else _) = _
        split <;> simp

section Seen

variable (entries : Array Dotted) (count : UInt32) (vv : Array UInt64) (slots : Array SyncSlot)
  (log : SyncLog) (seen : UInt64) (src : Array UInt8) (scratch : Array Dotted) (scratch_vv : Array UInt64)
  (fuel : Nat) (head : SyncHead) (rc : SyncReceipt) (out : Array Dotted) (out_vv : Array UInt64)
  (out_slots : Array SyncSlot) (out_scratch : Array Dotted) (out_scratch_vv : Array UInt64)

/-- **`seen` only advances, and never past the message.** Whatever a
successful `sync_receive_changes` returns, the new `seen` is at least the old one,
and is the old one or at most the scanned message's `hi`. -/
theorem sync_receive_seen (hs : sync_scan src vv.size.toUInt32 fuel = some (.Ok head))
    (h : sync_receive_changes entries count vv slots log seen src scratch scratch_vv fuel =
      some (.Ok rc, out, out_vv, out_slots, out_scratch, out_scratch_vv)) :
    seen ≤ rc.seen ∧ (rc.seen = seen ∨ rc.seen ≤ head.hi) := by
  have hrefl : seen ≤ seen := by rw [UInt64.le_iff_toNat_le]; omega
  unfold sync_receive_changes at h
  simp only [Option.bind_eq_bind, hs, Option.bind_some] at h
  split at h
  · simp at h
  · split at h
    · simp at h
      rw [← h.1]
      exact ⟨hrefl, Or.inl rfl⟩
    · rename_i hlo
      have hlo' : head.lo ≤ seen := by
        have : ¬ seen < head.lo := by simpa using hlo
        rw [UInt64.lt_iff_toNat_lt] at this
        rw [UInt64.le_iff_toNat_le]; omega
      split at h
      · simp at h
        rw [← h.1]
        exact ⟨hrefl, Or.inl rfl⟩
      · rename_i hhi
        have hhi' : seen ≤ head.hi := by
          have : ¬ head.hi ≤ seen := by simpa using hhi
          rw [UInt64.le_iff_toNat_le] at this ⊢; omega
        split at h
        · simp at h
        · split at h
          · cases hst : sync_receive_state entries count vv log src head scratch scratch_vv fuel with
            | none => simp [hst] at h
            | some p =>
              obtain ⟨r, o, ov, os, osv⟩ := p
              simp [hst] at h
              obtain ⟨hr, _⟩ := h
              subst hr
              have := (receive_state_ok entries count vv log src head scratch scratch_vv fuel rc o ov os osv
                hst).1
              rw [this]
              exact ⟨hhi', Or.inr (by rw [UInt64.le_iff_toNat_le]; omega)⟩
          · cases hst : sync_receive_deltas entries count vv slots log seen src head fuel with
            | none => simp [hst] at h
            | some p =>
              obtain ⟨r, o, ov, os⟩ := p
              simp [hst] at h
              obtain ⟨hr, _⟩ := h
              subst hr
              have := receive_deltas_seen entries count vv slots log seen src head fuel rc o ov os hlo' hhi'
                hst
              exact ⟨this.1, Or.inr this.2⟩

/-- **A full-state message keeps the invariant of the log.** On a log with
the invariant, a successful `sync_receive_changes` of a state message returns the
slots it was given and a log that refines the model unchanged or the
model's `start` at `next + 1` (the cut of `CausalSync.tla`: `D' = {}`,
`base' = c + 1`, `c' = c + 1`). -/
theorem sync_receive_state_refines {m : Model} (hm : Refines slots log m)
    (hs : sync_scan src vv.size.toUInt32 fuel = some (.Ok head)) (hk : head.kind = ENC_SYNC_STATE)
    (h : sync_receive_changes entries count vv slots log seen src scratch scratch_vv fuel =
      some (.Ok rc, out, out_vv, out_slots, out_scratch, out_scratch_vv)) :
    out_slots = slots ∧ (Refines slots rc.log m ∨ Refines slots rc.log (Model.start (m.next + 1))) := by
  unfold sync_receive_changes at h
  simp only [Option.bind_eq_bind, hs, Option.bind_some] at h
  split at h
  · simp at h
  · split at h
    · simp at h
      rw [← h.1]
      exact ⟨h.2.2.2.1.symm, Or.inl hm⟩
    · split at h
      · simp at h
        rw [← h.1]
        exact ⟨h.2.2.2.1.symm, Or.inl hm⟩
      · split at h
        · simp at h
        · rename_i hov
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hov
          have hnext : m.next < 2 ^ 63 - 1 := by
            have h1 := hov.1
            have : ¬ (2 ^ 63 - 1 ≤ log.next.toNat) := fun hh => h1 (by
              show SYNC_SEQ_MAX ≤ log.next
              rw [UInt64.le_iff_toNat_le]; exact hh)
            rw [hm.next] at this
            omega
          split at h
          · cases hst : sync_receive_state entries count vv log src head scratch scratch_vv fuel with
            | none => simp [hst] at h
            | some p =>
              obtain ⟨r, o, ov, os, osv⟩ := p
              simp [hst] at h
              obtain ⟨hr, _, _, hsl, _⟩ := h
              subst hr
              refine ⟨hsl.symm, ?_⟩
              rcases (receive_state_ok entries count vv log src head scratch scratch_vv fuel rc o ov os osv
                hst).2 with hl | hl
              · rw [hl]; exact Or.inl hm
              · rw [hl]
                have hn1 : (log.next + 1).toNat = m.next + 1 := by
                  rw [toNat_succ64 log.next (by rw [hm.next]; omega), hm.next]
                exact Or.inr ⟨hm.size, Nat.zero_le _, hn1, hn1, rfl, by show m.next + 1 ≤ _; omega,
                  fun _ hr => by simp [Model.start] at hr, fun _ hr => by simp [Model.start] at hr, rfl⟩
          · rename_i hne
            simp [hk] at hne

end Seen

end Oak.Stdlib.Crdt.SyncRefinement
