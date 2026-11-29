import Oak.Stdlib.StreamExtracted

/-!
# Oak.Stdlib.StreamLaws — laws of the extracted `stream` package

`StreamExtracted.lean` is generated from `stdlib/stream.oak`. These theorems
are about the extracted array-value semantics of the contract's pure parts:
the progress machine behind `read_full` and `write_all`, the limited read and write
windows and accounting rules, the copy machine,
the in-memory reader and writer, and `read_full` and `write_all` each bound
to two named operations. The extractor and compiler correspondence
described by `docs/spec/95-extraction.md` remains trusted; these are not
implementation-refinement or runtime aliasing proofs. The helpers take
function values and are extracted per bound operation, so the laws about
them over an arbitrary realization are the machine's.
-/

namespace Oak.Stdlib.Stream

/-! ## The progress machine -/

/-- `is_ready` is the test `status = Ready`, for any fuel. -/
theorem is_ready_eq (s : Status) (fuel : Nat) :
    is_ready s fuel = some (decide (s = .Ready)) := by
  cases s <;> rfl

/-- `pending` holds exactly while the stream has not stopped and the goal is
not met. -/
theorem pending_eq (p : Progress) (fuel : Nat) :
    pending p fuel = some (decide (p.status = .Ready ∧ p.done < p.goal)) := by
  cases h : p.status <;> simp [pending, is_ready, h]

/-- A progress that is not pending has met its goal or names why it stopped:
`read_full` and `write_all` return exactly the requested count or a status
other than `Ready`. -/
theorem stopped_complete_or_named (p : Progress) (fuel : Nat)
    (hinv : p.done ≤ p.goal) (h : pending p fuel = some false) :
    p.done = p.goal ∨ p.status ≠ .Ready := by
  rw [pending_eq] at h
  by_cases hs : p.status = .Ready
  · left
    have hnot : ¬ p.done < p.goal := by simpa [hs] using h
    have h1 : p.done.toNat ≤ p.goal.toNat := hinv
    have h2 : ¬ p.done.toNat < p.goal.toNat := hnot
    exact UInt32.toNat_inj.mp (by omega)
  · exact .inr hs

/-- `advance` is total and has this closed form: a count above the request is
clamped to it and recorded as `Failed`; otherwise the count is added, the
cause kept, and a `Ready` transfer of no bytes becomes `Stalled`. -/
theorem advance_eq (p : Progress) (t : Transfer) (fuel : Nat) :
    advance p t fuel = some
      (if t.count > p.goal - p.done then
        { done := p.done + (p.goal - p.done), goal := p.goal,
          status := .Failed, cause := 0 }
       else
        { done := p.done + t.count, goal := p.goal,
          status := if t.status = .Ready ∧ t.count = 0 then .Stalled else t.status,
          cause := t.cause }) := by
  unfold advance
  by_cases h : t.count > p.goal - p.done
  · simp [h]
  · cases hs : t.status <;> simp [h, is_ready]

/-- Within the request: the count is added exactly, without wrapping, the
goal is not exceeded, and the status and cause are the transfer's — the
exact committed prefix on every outcome. -/
theorem advance_within (p : Progress) (t : Transfer) (fuel : Nat)
    (hinv : p.done ≤ p.goal) (hfit : t.count ≤ p.goal - p.done) :
    ∃ q, advance p t fuel = some q ∧
      q.goal = p.goal ∧
      q.done.toNat = p.done.toNat + t.count.toNat ∧
      q.done ≤ q.goal ∧
      q.status = (if t.status = .Ready ∧ t.count = 0 then .Stalled else t.status) ∧
      q.cause = t.cause := by
  have h1 : p.done.toNat ≤ p.goal.toNat := hinv
  have hsub : (p.goal - p.done).toNat = p.goal.toNat - p.done.toNat :=
    UInt32.toNat_sub_of_le _ _ hinv
  have h2 : t.count.toNat ≤ (p.goal - p.done).toNat := hfit
  have hg := p.goal.toNat_lt
  have hnot : ¬ t.count > p.goal - p.done := by
    intro hgt
    have : (p.goal - p.done).toNat < t.count.toNat := hgt
    omega
  have hadd : (p.done + t.count).toNat = p.done.toNat + t.count.toNat := by
    rw [UInt32.toNat_add]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨{ done := p.done + t.count, goal := p.goal,
            status := if t.status = .Ready ∧ t.count = 0 then .Stalled else t.status,
            cause := t.cause },
    by rw [advance_eq, if_neg hnot], rfl, hadd, ?_, rfl, rfl⟩
  show (p.done + t.count).toNat ≤ p.goal.toNat
  omega

/-- Above the request: the progress stops at exactly the goal, `Failed`. -/
theorem advance_over (p : Progress) (t : Transfer) (fuel : Nat)
    (hinv : p.done ≤ p.goal) (hover : t.count > p.goal - p.done) :
    advance p t fuel =
      some { done := p.goal, goal := p.goal, status := .Failed, cause := 0 } := by
  have h1 : p.done.toNat ≤ p.goal.toNat := hinv
  have hsub : (p.goal - p.done).toNat = p.goal.toNat - p.done.toNat :=
    UInt32.toNat_sub_of_le _ _ hinv
  have hg := p.goal.toNat_lt
  have hback : p.done + (p.goal - p.done) = p.goal := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_add, hsub]
    exact (Nat.mod_eq_of_lt (by omega)).trans (by omega)
  rw [advance_eq, if_pos hover, hback]

/-- The invariant `done ≤ goal` is preserved by every transfer, whatever the
realization returns, and the count never decreases: the cumulative count
cannot overflow and `rest` cannot wrap. -/
theorem advance_bounded (p : Progress) (t : Transfer) (fuel : Nat)
    (hinv : p.done ≤ p.goal) :
    ∃ q, advance p t fuel = some q ∧ q.goal = p.goal ∧ q.done ≤ q.goal ∧
      p.done ≤ q.done := by
  by_cases hover : t.count > p.goal - p.done
  · exact ⟨_, advance_over p t fuel hinv hover, rfl, UInt32.le_refl _, hinv⟩
  · have hfit : t.count ≤ p.goal - p.done := UInt32.not_lt.mp hover
    obtain ⟨q, hq, hgoal, hdone, hle, _, _⟩ := advance_within p t fuel hinv hfit
    refine ⟨q, hq, hgoal, hle, ?_⟩
    show p.done.toNat ≤ q.done.toNat
    omega

/-- Progress or stop: after any transfer the count strictly grew or the
status is no longer `Ready`. A loop over `pending` therefore runs at most
`goal - done` more times against any realization, including one that
returns zero progress forever. -/
theorem advance_progress_or_stop (p : Progress) (t : Transfer) (fuel : Nat)
    (hinv : p.done ≤ p.goal) :
    ∃ q, advance p t fuel = some q ∧ (q.status ≠ .Ready ∨ p.done < q.done) := by
  by_cases hover : t.count > p.goal - p.done
  · exact ⟨_, advance_over p t fuel hinv hover, .inl (by simp)⟩
  · have hfit : t.count ≤ p.goal - p.done := UInt32.not_lt.mp hover
    obtain ⟨q, hq, _, hdone, _, hstatus, _⟩ := advance_within p t fuel hinv hfit
    refine ⟨q, hq, ?_⟩
    by_cases hs : t.status = .Ready
    · by_cases hz : t.count = 0
      · left
        rw [hstatus, if_pos ⟨hs, hz⟩]
        simp
      · right
        have hpos : 0 < t.count.toNat := by
          rcases Nat.eq_zero_or_pos t.count.toNat with h0 | h0
          · exact absurd (UInt32.toNat_inj.mp (by simpa using h0)) hz
          · exact h0
        show p.done.toNat < q.done.toNat
        omega
    · left
      rw [hstatus, if_neg (fun h => hs h.1)]
      exact hs

/-- A `Ready` transfer of no bytes is named: the progress is `Stalled`. -/
theorem advance_ready_zero_stalls (p : Progress) (cause : Int32) (fuel : Nat) :
    advance p { count := 0, status := .Ready, cause := cause } fuel =
      some { done := p.done, goal := p.goal, status := .Stalled, cause := cause } := by
  have hnot : ¬ (0 : UInt32) > p.goal - p.done := UInt32.not_lt_zero
  rw [advance_eq, if_neg hnot]
  simp

/-- `resume` keeps the count and the goal and clears the stop. -/
theorem resume_eq (p : Progress) (fuel : Nat) :
    resume p fuel = some { done := p.done, goal := p.goal, status := .Ready, cause := 0 } := rfl

/-! ## `write_all` against two named sinks

`write_all` is extracted once per named sink the driver binds
(`compiler/lean_stdlib_extract_test.go`). These are the library's loop, not
a model of it.
-/

private theorem toUInt32_toNat_of_lt (n : Nat) (h : n < 2 ^ 32) :
    n.toUInt32.toNat = n := by
  show (UInt32.ofNat _).toNat = _
  rw [UInt32.toNat_ofNat']
  exact Nat.mod_eq_of_lt h

/-- Termination under an adversarial sink: against a sink that reports
`Ready` and takes nothing, `write_all` makes one request and stops with no
bytes written and the stall named. Two fuel steps suffice for any length. -/
theorem write_all_refused_stalls (src : Array UInt8) (fuel : Nat)
    (hne : 0 < src.size) (hsmall : src.size < 2 ^ 32) :
    drive_write_all_refused src (fuel + 2) =
      some { done := 0, goal := src.size.toUInt32, status := .Stalled, cause := 0 } := by
  have hpos : (0 : UInt32) < src.size.toUInt32 := by
    show (0 : UInt32).toNat < src.size.toUInt32.toNat
    rw [toUInt32_toNat_of_lt _ hsmall]
    exact hne
  simp [drive_write_all_refused, oak_apply__write_uall__into__drive_urefuses,
    oak_apply__write_uall__into__drive_urefuses.loop1, begin, pending_eq, rest,
    drive_refuses, ready, advance_eq, hpos]

/-- An empty source asks nothing of the sink. -/
theorem write_all_refused_empty (fuel : Nat) :
    drive_write_all_refused #[] (fuel + 1) =
      some { done := 0, goal := 0, status := .Ready, cause := 0 } := by
  simp [drive_write_all_refused, oak_apply__write_uall__into__drive_urefuses,
    oak_apply__write_uall__into__drive_urefuses.loop1, begin, pending_eq]

/-- Against a sink that takes every byte, `write_all` returns exactly the
requested count after one request. -/
theorem write_all_accepted_complete (src : Array UInt8) (fuel : Nat)
    (hsmall : src.size < 2 ^ 32) :
    drive_write_all_accepted src (fuel + 2) =
      some { done := src.size.toUInt32, goal := src.size.toUInt32, status := .Ready, cause := 0 } := by
  have hsz := toUInt32_toNat_of_lt _ hsmall
  by_cases hne : 0 < src.size
  · have hpos : (0 : UInt32) < src.size.toUInt32 := by
      show (0 : UInt32).toNat < src.size.toUInt32.toNat
      rw [hsz]
      exact hne
    have hnz : src.size.toUInt32 ≠ 0 := by
      intro h0
      rw [h0] at hpos
      exact UInt32.not_lt_zero hpos
    have hirr : ¬ src.size.toUInt32 < src.size.toUInt32 := UInt32.lt_irrefl _
    simp [drive_write_all_accepted, oak_apply__write_uall__into__drive_uaccepts,
      oak_apply__write_uall__into__drive_uaccepts.loop1, begin, pending_eq, rest,
      drive_accepts, ready, advance_eq, hpos, hsz, hnz, hirr]
  · have h0 : src.size = 0 := by omega
    simp [drive_write_all_accepted, oak_apply__write_uall__into__drive_uaccepts,
      oak_apply__write_uall__into__drive_uaccepts.loop1, begin, pending_eq, h0]

/-! ## The copy machine -/

/-- The copy invariant: `given ≤ taken ≤ limit`, and the bytes taken but not
yet given are exactly the held interval `scratch[lo:hi]`. -/
def CopyInv (c : Copy) : Prop :=
  c.given.toNat ≤ c.taken.toNat ∧ c.taken.toNat ≤ c.limit.toNat ∧
    c.lo.toNat ≤ c.hi.toNat ∧
    c.taken.toNat - c.given.toNat = c.hi.toNat - c.lo.toNat

theorem copy_begin_inv (limit : UInt64) (fuel : Nat) :
    ∃ c, copy_begin limit fuel = some c ∧ CopyInv c ∧ c.limit = limit := by
  refine ⟨_, rfl, ?_, rfl⟩
  simp [CopyInv]

/-- Explicit retry clears only the selected endpoint. Both operations
preserve the copy invariant and the exact held interval. -/
theorem copy_resume_endpoints (c : Copy) (fuel : Nat) (valid : CopyInv c) :
    let s := { c with source := Status.Ready, source_cause := 0 }
    let d := { c with sink := Status.Ready, sink_cause := 0 }
    copy_resume_source c fuel = some s ∧ CopyInv s ∧
      copy_resume_sink c fuel = some d ∧ CopyInv d := by
  exact ⟨rfl, valid, rfl, valid⟩

/-- At the callback boundary an honest transfer passes through exactly.
An overcount carries zero confirmed bytes and a failure. -/
theorem copy_checked_eq (offered : UInt32) (t : Transfer) (fuel : Nat) :
    checked_count offered t fuel =
      some (if t.count > offered then ⟨0, .Failed, 0⟩ else t) := by
  by_cases h : t.count > offered <;> simp [checked_count, h, failed]

/-- The offered span has exactly the smaller of the remaining budget and the
destination size, including when the budget exceeds the entire u32 range. -/
theorem bounded_request_min (left : UInt64) (capacity : UInt32) (fuel : Nat) :
    ∃ n, bounded_request left capacity fuel = some n ∧ n.toNat = min left.toNat capacity.toNat := by
  by_cases h : left < capacity.toUInt64
  · have small := capacity.toNat_lt
    have lt : left.toNat < capacity.toNat := by simpa [UInt64.lt_iff_toNat_lt] using h
    exact ⟨left.toUInt32, by simp [bounded_request, h],
      by rw [UInt64.toNat_toUInt32, Nat.mod_eq_of_lt (by omega), Nat.min_eq_left (by omega)]⟩
  · have le : capacity.toNat ≤ left.toNat := by simpa [UInt64.lt_iff_toNat_lt] using h
    exact ⟨capacity, by simp [bounded_request, h], (Nat.min_eq_right le).symm⟩

/-- Every callback outcome debits exactly the confirmed count. A spurious
overcount leaves the budget intact. A zero-progress Ready reply stalls. -/
theorem finish_limited_exact (left : UInt64) (n : UInt32) (raw : Transfer) (fuel : Nat) :
    let t : Transfer := if raw.count > n then ⟨0, .Failed, 0⟩ else raw
    finish_limited #[left] n raw fuel =
      some (if t.count = 0 ∧ t.status = .Ready then ⟨0, .Stalled, 0⟩ else t,
        #[left - t.count.toUInt64]) := by
  by_cases h : raw.count > n
  · simp [finish_limited, copy_checked_eq, h, is_ready]
  · by_cases z : raw.count = 0 <;> cases hs : raw.status <;>
      simp [finish_limited, copy_checked_eq, h, z, hs, is_ready, stalled]

/-- The subtraction used to account for a limited transfer is exact in natural numbers. -/
theorem limited_budget_conserved (left : UInt64) (capacity : UInt32) (raw : Transfer) (fuel : Nat) :
    ∃ n t rest, bounded_request left capacity fuel = some n ∧
      finish_limited #[left] n raw fuel = some (t, #[rest]) ∧
      t.count.toNat + rest.toNat = left.toNat ∧ t.count ≤ n := by
  obtain ⟨n, req, size⟩ := bounded_request_min left capacity fuel
  have fits : n.toNat ≤ left.toNat := size ▸ Nat.min_le_left _ _
  by_cases over : raw.count > n
  · exact ⟨n, ⟨0, .Failed, 0⟩, left, req,
      by simp [finish_limited_exact, over], by simp, by simp⟩
  · have le : raw.count.toNat ≤ n.toNat := by change ¬ n.toNat < raw.count.toNat at over; omega
    have sub : (left - raw.count.toUInt64).toNat = left.toNat - raw.count.toNat := by
      rw [UInt64.toNat_sub_of_le _ _ (by change raw.count.toUInt64.toNat ≤ left.toNat; simpa using Nat.le_trans le fits),
        UInt32.toNat_toUInt64]
    refine ⟨n, _, _, req, finish_limited_exact left n raw fuel, ?_, ?_⟩ <;>
      simp only [over, if_false] <;> split <;> rename_i h
    · simp [h.1]
    · change raw.count.toNat + (left - raw.count.toUInt64).toNat = left.toNat
      omega
    · simp
    · exact le

/-- Even a source that fills every byte leaves the destination unchanged on
the empty and exhausted fast paths. These hold with zero execution fuel. -/
theorem limited_empty_or_exhausted (left : UInt64) (dst : Array UInt8) (fuel : Nat)
    (nonempty : dst.size.toUInt32 ≠ 0) :
    drive_read_limited_filled #[left] #[] fuel = some (⟨0, .Ready, 0⟩, #[left], #[]) ∧
    drive_read_limited_filled #[0] dst fuel = some (⟨0, .End, 0⟩, #[0], dst) := by
  constructor
  · rfl
  · have pos : (0 : UInt64) < dst.size.toUInt32.toUInt64 := by
      change 0 < dst.size.toUInt32.toUInt64.toNat
      rw [UInt32.toNat_toUInt64]
      exact Nat.pos_of_ne_zero (fun h => nonempty (UInt32.toNat_inj.mp h))
    simp [drive_read_limited_filled, oak_apply__read_ulimited__from__drive_ufills,
      nonempty, bounded_request, pos, ended]

/-- An accepting sink receives the entire bounded prefix. The caller retains
exactly the unused budget, even when the original quota exceeds a u32. -/
theorem write_limited_accepted (left : UInt64) (src : Array UInt8) (fuel : Nat)
    (small : src.size < 2 ^ 32) :
    ∃ t rest, drive_write_limited_accepted #[left] src fuel = some (t, #[rest]) ∧
      t.count.toNat = min left.toNat src.size ∧
      t.count.toNat + rest.toNat = left.toNat ∧
      t.status = (if src.size ≠ 0 ∧ left = 0 then .End else .Ready) ∧ t.cause = 0 := by
  have cap := toUInt32_toNat_of_lt _ small
  by_cases empty : src.size = 0
  · exact ⟨⟨0, .Ready, 0⟩, left, by simp [drive_write_limited_accepted,
      oak_apply__write_ulimited__into__drive_uaccepts, empty, ready], by simp [empty]⟩
  have nz : src.size.toUInt32 ≠ 0 := fun h => empty (by simpa [h] using cap.symm)
  obtain ⟨n, req, hn⟩ := bounded_request_min left src.size.toUInt32 fuel
  rw [cap] at hn
  by_cases z : left = 0
  · subst left
    have zero : n = 0 := UInt32.toNat_inj.mp (by simpa using hn)
    subst n
    exact ⟨⟨0, .End, 0⟩, 0, by simp [drive_write_limited_accepted,
      oak_apply__write_ulimited__into__drive_uaccepts, req, nz, ended], by simp [empty]⟩
  have pos : left.toNat ≠ 0 := fun h => z (UInt64.toNat_inj.mp h)
  have nn : n ≠ 0 := by intro h; rw [h] at hn; simp at hn; omega
  have fits : n.toNat ≤ src.size := hn ▸ Nat.min_le_right _ _
  have le : n.toUInt64 ≤ left := by
    change n.toUInt64.toNat ≤ left.toNat
    simpa [hn] using Nat.min_le_left left.toNat src.size
  refine ⟨⟨n, .Ready, 0⟩, left - n.toUInt64, ?_, hn, ?_, by simp [z], rfl⟩
  · simp [drive_write_limited_accepted, oak_apply__write_ulimited__into__drive_uaccepts,
      req, nz, nn, drive_accepts, Nat.min_eq_left fits, ready, finish_limited_exact]
  · change n.toNat + (left - n.toUInt64).toNat = left.toNat
    rw [UInt64.toNat_sub_of_le _ _ le, UInt32.toNat_toUInt64]
    omega

/-- The next read never asks for more than the scratch holds nor for more
than the limit leaves: `taken` cannot pass `limit`. -/
theorem copy_request_bound (c : Copy) (capacity : UInt32) (fuel : Nat)
    (hinv : CopyInv c) :
    ∃ r, copy_request c capacity fuel = some r ∧
      r.toNat ≤ capacity.toNat ∧ c.taken.toNat + r.toNat ≤ c.limit.toNat := by
  obtain ⟨_, hle, _, _⟩ := hinv
  have hsub := UInt64.toNat_sub_of_le c.limit c.taken hle
  obtain ⟨r, hr, size⟩ := bounded_request_min (c.limit - c.taken) capacity fuel
  exact ⟨r, by simp [copy_request, hr], by omega, by change c.taken.toNat ≤ c.limit.toNat at hle; omega⟩

/-- `copy_took` is total and has this closed form. -/
theorem copy_took_eq (c : Copy) (request : UInt32) (t : Transfer) (fuel : Nat) :
    copy_took c request t fuel = some
      (if t.count > request then
        { c with taken := c.taken + request.toUInt64, lo := 0, hi := request,
                 source := .Failed, source_cause := 0 }
       else
        { c with taken := c.taken + t.count.toUInt64, lo := 0, hi := t.count,
                 source := if t.status = .Ready ∧ t.count = 0 then .Stalled else t.status,
                 source_cause := t.cause }) := by
  unfold copy_took
  by_cases h : t.count > request
  · simp [h]
  · cases hs : t.status <;> simp [h, is_ready]

/-- `copy_gave` is total and has this closed form. -/
theorem copy_gave_eq (c : Copy) (t : Transfer) (fuel : Nat) :
    copy_gave c t fuel = some
      (if t.count > c.hi - c.lo then
        { c with given := c.given + (c.hi - c.lo).toUInt64, lo := c.lo + (c.hi - c.lo),
                 sink := .Failed, sink_cause := 0 }
       else
        { c with given := c.given + t.count.toUInt64, lo := c.lo + t.count,
                 sink := if t.status = .Ready ∧ t.count = 0 then .Stalled else t.status,
                 sink_cause := t.cause }) := by
  unfold copy_gave
  by_cases h : t.count > c.hi - c.lo
  · simp [h]
  · cases hs : t.status <;> simp [h, is_ready]

/-- A rejected source overcount cannot queue or deliver previous scratch
contents. The destination's status and both totals are preserved. -/
theorem copy_rejects_read_overcount (c : Copy) (n : UInt32) (t : Transfer) (fuel : Nat)
    (over : t.count > n) :
    (do let reply ← checked_count n t fuel
        copy_took c n reply fuel) =
      some { c with lo := 0, hi := 0, source := .Failed, source_cause := 0 } := by
  simp [copy_checked_eq, over, copy_took_eq]

/-- A rejected sink overcount keeps the entire unsent suffix and the
source outcome, including a simultaneous EOF or failure. -/
theorem copy_rejects_write_overcount (c : Copy) (t : Transfer) (fuel : Nat)
    (over : t.count > c.hi - c.lo) :
    (do let reply ← checked_count (c.hi - c.lo) t fuel
        copy_gave c reply fuel) =
      some { c with sink := .Failed, sink_cause := 0 } := by
  simp [copy_checked_eq, over, copy_gave_eq]

/-- A read step keeps the invariant when nothing is held and the request is
within the limit (`copy_request_bound`): the bytes taken become the held
interval, `given` is untouched, and `taken` grows by the bytes reported,
clamped to the request. -/
theorem copy_took_inv (c : Copy) (request : UInt32) (t : Transfer) (fuel : Nat)
    (hinv : CopyInv c) (hempty : c.lo = c.hi)
    (hreq : c.taken.toNat + request.toNat ≤ c.limit.toNat) :
    ∃ c', copy_took c request t fuel = some c' ∧ CopyInv c' ∧
      c'.given = c.given ∧ c'.limit = c.limit ∧ c'.lo = 0 ∧
      c'.taken.toNat = c.taken.toNat + c'.hi.toNat ∧
      c'.hi.toNat = min t.count.toNat request.toNat := by
  obtain ⟨hgt, hle, hlohi, hheld⟩ := hinv
  have hl := c.limit.toNat_lt
  have hheld0 : c.taken.toNat - c.given.toNat = 0 := by rw [hheld, hempty]; omega
  have hadd : ∀ n : UInt32, n.toNat ≤ request.toNat →
      (c.taken + n.toUInt64).toNat = c.taken.toNat + n.toNat := by
    intro n hn
    rw [UInt64.toNat_add, UInt32.toNat_toUInt64]
    exact Nat.mod_eq_of_lt (by omega)
  by_cases hover : t.count > request
  · have hover' : request.toNat < t.count.toNat := hover
    rw [copy_took_eq, if_pos hover]
    refine ⟨_, rfl, ?_, rfl, rfl, rfl, ?_, ?_⟩
    · have := hadd request (Nat.le_refl _)
      simp only [CopyInv]
      refine ⟨by omega, by omega, by simp, ?_⟩
      simp
      omega
    · exact hadd request (Nat.le_refl _)
    · show request.toNat = min t.count.toNat request.toNat
      omega
  · have hfit : t.count.toNat ≤ request.toNat := UInt32.not_lt.mp hover
    rw [copy_took_eq, if_neg hover]
    refine ⟨_, rfl, ?_, rfl, rfl, rfl, ?_, ?_⟩
    · have := hadd t.count hfit
      simp only [CopyInv]
      refine ⟨by omega, by omega, by simp, ?_⟩
      simp
      omega
    · exact hadd t.count hfit
    · show t.count.toNat = min t.count.toNat request.toNat
      omega

/-- A write step keeps the invariant: `given` and `lo` advance by the same
count — the bytes accepted are the front of the held interval, in order —
and `taken`, `hi` and the limit are untouched. -/
theorem copy_gave_inv (c : Copy) (t : Transfer) (fuel : Nat) (hinv : CopyInv c) :
    ∃ c', copy_gave c t fuel = some c' ∧ CopyInv c' ∧
      c'.taken = c.taken ∧ c'.limit = c.limit ∧ c'.hi = c.hi ∧
      c'.given.toNat - c.given.toNat = c'.lo.toNat - c.lo.toNat ∧
      c'.lo.toNat - c.lo.toNat = min t.count.toNat (c.hi.toNat - c.lo.toNat) := by
  obtain ⟨hgt, hle, hlohi, hheld⟩ := hinv
  have hl := c.limit.toNat_lt
  have hh := c.hi.toNat_lt
  have hsub : (c.hi - c.lo).toNat = c.hi.toNat - c.lo.toNat :=
    UInt32.toNat_sub_of_le _ _ hlohi
  have hgiven : ∀ n : UInt32, n.toNat ≤ c.hi.toNat - c.lo.toNat →
      (c.given + n.toUInt64).toNat = c.given.toNat + n.toNat := by
    intro n hn
    rw [UInt64.toNat_add, UInt32.toNat_toUInt64]
    exact Nat.mod_eq_of_lt (by omega)
  have hlo : ∀ n : UInt32, n.toNat ≤ c.hi.toNat - c.lo.toNat →
      (c.lo + n).toNat = c.lo.toNat + n.toNat := by
    intro n hn
    rw [UInt32.toNat_add]
    exact Nat.mod_eq_of_lt (by omega)
  by_cases hover : t.count > c.hi - c.lo
  · have hover' : (c.hi - c.lo).toNat < t.count.toNat := hover
    have h1 := hgiven (c.hi - c.lo) (by omega)
    have h2 := hlo (c.hi - c.lo) (by omega)
    rw [copy_gave_eq, if_pos hover]
    refine ⟨_, rfl, ?_, rfl, rfl, rfl, ?_, ?_⟩
    · simp only [CopyInv]
      refine ⟨by omega, by omega, by omega, by omega⟩
    · show (c.given + (c.hi - c.lo).toUInt64).toNat - c.given.toNat =
        (c.lo + (c.hi - c.lo)).toNat - c.lo.toNat
      omega
    · show (c.lo + (c.hi - c.lo)).toNat - c.lo.toNat = _
      omega
  · have hfit : t.count.toNat ≤ (c.hi - c.lo).toNat := UInt32.not_lt.mp hover
    have h1 := hgiven t.count (by omega)
    have h2 := hlo t.count (by omega)
    rw [copy_gave_eq, if_neg hover]
    refine ⟨_, rfl, ?_, rfl, rfl, rfl, ?_, ?_⟩
    · simp only [CopyInv]
      refine ⟨by omega, by omega, by omega, by omega⟩
    · show (c.given + t.count.toUInt64).toNat - c.given.toNat =
        (c.lo + t.count).toNat - c.lo.toNat
      omega
    · show (c.lo + t.count).toNat - c.lo.toNat = _
      omega

/-- Progress or stop for a read step: `taken` strictly grew or the source is
no longer `Ready`. -/
theorem copy_took_progress_or_stop (c : Copy) (request : UInt32) (t : Transfer)
    (fuel : Nat) (hinv : CopyInv c) (hempty : c.lo = c.hi)
    (hreq : c.taken.toNat + request.toNat ≤ c.limit.toNat) :
    ∃ c', copy_took c request t fuel = some c' ∧
      (c'.source ≠ .Ready ∨ c.taken < c'.taken) := by
  obtain ⟨c', hc', _, _, _, _, htaken, hhi⟩ := copy_took_inv c request t fuel hinv hempty hreq
  refine ⟨c', hc', ?_⟩
  rw [copy_took_eq] at hc'
  by_cases hover : t.count > request
  · rw [if_pos hover] at hc'
    left
    rw [← Option.some.inj hc']
    simp
  · rw [if_neg hover] at hc'
    by_cases hs : t.status = .Ready
    · by_cases hz : t.count = 0
      · left
        rw [← Option.some.inj hc']
        simp [hs, hz]
      · right
        have hpos : 0 < t.count.toNat := by
          rcases Nat.eq_zero_or_pos t.count.toNat with h0 | h0
          · exact absurd (UInt32.toNat_inj.mp (by simpa using h0)) hz
          · exact h0
        have hfit : t.count.toNat ≤ request.toNat := UInt32.not_lt.mp hover
        show c.taken.toNat < c'.taken.toNat
        omega
    · left
      rw [← Option.some.inj hc']
      simp [hs]

/-- Progress or stop for a write step: `given` strictly grew or the sink is
no longer `Ready`. With `copy_took_progress_or_stop` this bounds the copy
loop by `2 * limit + 2` transfers against any pair of realizations. -/
theorem copy_gave_progress_or_stop (c : Copy) (t : Transfer) (fuel : Nat)
    (hinv : CopyInv c) :
    ∃ c', copy_gave c t fuel = some c' ∧
      (c'.sink ≠ .Ready ∨ c.given < c'.given) := by
  obtain ⟨c', hc', hinv', _, _, _, hgiven, hlo⟩ := copy_gave_inv c t fuel hinv
  obtain ⟨hgt', _, _, _⟩ := hinv'
  obtain ⟨hgt, _, hlohi, hheld⟩ := hinv
  have hsub : (c.hi - c.lo).toNat = c.hi.toNat - c.lo.toNat :=
    UInt32.toNat_sub_of_le _ _ hlohi
  refine ⟨c', hc', ?_⟩
  rw [copy_gave_eq] at hc'
  by_cases hover : t.count > c.hi - c.lo
  · rw [if_pos hover] at hc'
    left
    rw [← Option.some.inj hc']
    simp
  · rw [if_neg hover] at hc'
    by_cases hs : t.status = .Ready
    · by_cases hz : t.count = 0
      · left
        rw [← Option.some.inj hc']
        simp [hs, hz]
      · right
        have hpos : 0 < t.count.toNat := by
          rcases Nat.eq_zero_or_pos t.count.toNat with h0 | h0
          · exact absurd (UInt32.toNat_inj.mp (by simpa using h0)) hz
          · exact h0
        have hfit : t.count.toNat ≤ (c.hi - c.lo).toNat := UInt32.not_lt.mp hover
        have hlo' : c'.lo.toNat = c.lo.toNat + t.count.toNat := by
          rw [← Option.some.inj hc']
          show (c.lo + t.count).toNat = _
          rw [UInt32.toNat_add]
          have hh := c.hi.toNat_lt
          exact Nat.mod_eq_of_lt (by omega)
        show c.given.toNat < c'.given.toNat
        omega
    · left
      rw [← Option.some.inj hc']
      simp [hs]

/-! ## The in-memory reader and writer

Array lengths must fit the Oak `u32` length domain. Each loop needs one fuel
step per copied byte and one final guard step.
-/

/-- The remaining suffix of the shared prefix loop writes only `dst[i, n)`, from the
same positions of the source view. -/
private theorem prefix_loop_spec (u : Array UInt8) (n : UInt32) (fuel : Nat) :
    ∀ (dst : Array UInt8) (i : UInt32),
      n.toNat ≤ dst.size → i.toNat ≤ n.toNat → n.toNat - i.toNat < fuel →
      ∃ dst' i', copy_prefix.loop1 dst u n i fuel = some (dst', i') ∧
        dst'.size = dst.size ∧
        ∀ k, dst'.getD k 0 =
          if i.toNat ≤ k ∧ k < n.toNat then u.getD k 0 else dst.getD k 0 := by
  induction fuel with
  | zero => intro dst i _ _ hf; omega
  | succ fuel ih =>
    intro dst i hfit hi hf
    unfold copy_prefix.loop1
    have hn := n.toNat_lt
    by_cases hlt : i.toNat < n.toNat
    · have hc : decide (i < n) = true := decide_eq_true hlt
      simp only [hc, ↓reduceIte]
      have hi1 : (i + 1).toNat = i.toNat + 1 := by
        rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 by decide]
        exact Nat.mod_eq_of_lt (by omega)
      obtain ⟨dst', i', heq, hsize, hget⟩ :=
        ih (dst.setIfInBounds i.toNat (u.getD i.toNat 0)) (i + 1)
          (by simpa only [Array.size_setIfInBounds] using hfit)
          (by omega) (by omega)
      refine ⟨dst', i', heq, by simpa only [Array.size_setIfInBounds] using hsize, ?_⟩
      intro k
      rw [hget k]
      by_cases hk : (i + 1).toNat ≤ k ∧ k < n.toNat
      · rw [if_pos hk, if_pos ⟨by omega, hk.2⟩]
      · rw [if_neg hk, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
        by_cases hki : i.toNat = k
        · rw [if_pos hki, if_pos (by omega), Option.getD_some,
            if_pos ⟨by omega, by omega⟩, hki]
        · rw [if_neg hki, ← Array.getD_eq_getD_getElem?, if_neg (by omega)]
    · have hc : decide (i < n) = false := decide_eq_false hlt
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      refine ⟨dst, i, rfl, rfl, ?_⟩
      intro k
      rw [if_neg (by omega)]

/-- The shared kernel returns the shorter length and preserves every byte
past that prefix. -/
private theorem copy_prefix_spec (dst src : Array UInt8) (fuel : Nat)
    (hd : dst.size < 2 ^ 32) (hs : src.size < 2 ^ 32)
    (hf : min dst.size src.size < fuel) :
    ∃ n out, copy_prefix dst src fuel = some (n, out) ∧
      n.toNat = min dst.size src.size ∧ out.size = dst.size ∧
      ∀ k, out.getD k 0 = if k < n.toNat then src.getD k 0 else dst.getD k 0 := by
  let n := if dst.size.toUInt32 < src.size.toUInt32 then dst.size.toUInt32 else src.size.toUInt32
  have dn := toUInt32_toNat_of_lt _ hd
  have sn := toUInt32_toNat_of_lt _ hs
  have hn : n.toNat = min dst.size src.size := by
    dsimp only [n]
    split <;> rename_i h
    · change dst.size.toUInt32.toNat < src.size.toUInt32.toNat at h
      omega
    · change ¬ dst.size.toUInt32.toNat < src.size.toUInt32.toNat at h
      omega
  obtain ⟨out, i, hc, ho, hget⟩ := prefix_loop_spec src n fuel dst 0
    (by omega) (by simp) (by simp; omega)
  refine ⟨n, out, ?_, hn, ho, ?_⟩
  · unfold copy_prefix
    simp only [decide_eq_true_eq]
    change ((copy_prefix.loop1 dst src n 0 fuel).bind _) = _
    rw [hc]
    rfl
  · simpa using hget

/-- Offsets covered by the constant-width stores in the C short-copy path.
For one to three bytes it stores the first, middle and last byte. For four
to 64 it stores a block at each end. -/
def shortCopyStores (n k : Nat) : Prop :=
  if n < 4 then k = 0 ∨ k = n / 2 ∨ k = n - 1
  else
    let width := if 32 ≤ n then 32 else if 16 ≤ n then 16 else if 8 ≤ n then 8 else 4
    k < width ∨ (n - width ≤ k ∧ k < n - width + width)

instance (n k : Nat) : Decidable (shortCopyStores n k) := by
  unfold shortCopyStores
  split <;> infer_instance

theorem shortCopyStores_iff (n k : Nat) (pos : 0 < n) (small : n ≤ 64) :
    shortCopyStores n k ↔ k < n := by
  unfold shortCopyStores
  split
  · omega
  · dsimp only
    split <;> (try split) <;> (try split) <;> omega

/-- On separate source and destination storage, each store puts the
corresponding source byte at that offset. Repeated stores agree. The model
of the optimized stores gives exactly the extracted kernel's result,
including the untouched suffix and the count returned. -/
theorem shortCopy_refines_prefix (dst src : Array UInt8) (fuel : Nat)
    (hd : dst.size < 2 ^ 32) (hs : src.size < 2 ^ 32)
    (pos : 0 < min dst.size src.size) (small : min dst.size src.size ≤ 64)
    (hf : min dst.size src.size < fuel) :
    ∃ n out, copy_prefix dst src fuel = some (n, out) ∧
      n.toNat = min dst.size src.size ∧ out.size = dst.size ∧
      ∀ k, out.getD k 0 =
        (if shortCopyStores n.toNat k then src.getD k 0 else dst.getD k 0) := by
  obtain ⟨n, out, run, count, size, bytes⟩ := copy_prefix_spec dst src fuel hd hs hf
  refine ⟨n, out, run, count, size, fun k => ?_⟩
  simpa only [shortCopyStores_iff n.toNat k (by omega) (by omega)] using bytes k

/-- One in-memory read moves exactly `min(len(dst), unread)` bytes: the
count, the status (`Ready` when the request was met, `End` when the view
ran out first), the advanced position, the copied prefix in order, and the
untouched rest of the destination. -/
theorem read_spec (at_ : UInt32) (src dst : Array UInt8) (fuel : Nat)
    (hsrc : src.size < 2 ^ 32) (hdst : dst.size < 2 ^ 32)
    (hat : at_.toNat ≤ src.size)
    (hf : min dst.size (src.size - at_.toNat) < fuel) :
    ∃ t pos' dst', read #[at_] src dst fuel = some (t, pos', dst') ∧
      t.count.toNat = min dst.size (src.size - at_.toNat) ∧
      t.status = (if dst.size ≤ src.size - at_.toNat then Status.Ready else Status.End) ∧
      t.cause = 0 ∧
      pos'.size = 1 ∧ (pos'.getD 0 0).toNat = at_.toNat + t.count.toNat ∧
      dst'.size = dst.size ∧
      ∀ k, dst'.getD k 0 =
        if k < t.count.toNat then src.getD (at_.toNat + k) 0 else dst.getD k 0 := by
  have hs := toUInt32_toNat_of_lt _ hsrc
  have hd := toUInt32_toNat_of_lt _ hdst
  have valid : at_ ≤ src.size.toUInt32 := by change at_.toNat ≤ src.size.toUInt32.toNat; omega
  have stop : at_.toNat + (src.size.toUInt32 - at_).toNat = src.size := by
    rw [UInt32.toNat_sub_of_le _ _ valid, hs, Nat.add_sub_of_le hat]
  let tail := src.extract at_.toNat src.size
  have ts : tail.size = src.size - at_.toNat := by simp [tail]
  obtain ⟨n, out, hc, hn, ho, hget⟩ := copy_prefix_spec dst tail fuel hdst
    (by omega) (by simpa only [ts] using hf)
  rw [ts] at hn
  have moved : (at_ + n).toNat = at_.toNat + n.toNat := by
    rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have fits : n = dst.size.toUInt32 ↔ dst.size ≤ src.size - at_.toNat := by
    rw [← UInt32.toNat_inj, hd, hn]; omega
  let status := if dst.size ≤ src.size - at_.toNat then Status.Ready else Status.End
  refine ⟨⟨n, status, 0⟩, #[at_ + n], out, ?_, hn, rfl, rfl, rfl, moved, ho, ?_⟩
  · have pos : (#[at_] : Array UInt32).getD 0 0 = at_ := rfl
    dsimp only [tail] at hc
    simp only [read, pos, stop, hc]
    by_cases h : dst.size ≤ src.size - at_.toNat
    · simp [valid, ho, fits.mpr h, status, h, ready]
    · have short : n ≠ dst.size.toUInt32 := fun e => h (fits.mp e)
      simp [valid, ho, short, status, h, ended]
  · intro k
    rw [hget k]
    split <;> rename_i hk
    · simp only [tail, Array.getD_eq_getD_getElem?, Array.getElem?_extract, Nat.min_self, if_pos (show k < src.size - at_.toNat by omega)]
    · rfl

/-- One in-memory write accepts exactly `min(len(src), free)` bytes: the
count, the status (`Ready` when every byte was taken, `End` when the span
filled first), the advanced length, the accepted prefix placed in order
after the bytes already written, and every other destination byte
untouched — the committed prefix is reported, never lost. -/
theorem write_spec (at_ : UInt32) (dst src : Array UInt8) (fuel : Nat)
    (hsrc : src.size < 2 ^ 32) (hdst : dst.size < 2 ^ 32)
    (hat : at_.toNat ≤ dst.size)
    (hf : min src.size (dst.size - at_.toNat) < fuel) :
    ∃ t len' dst', write #[at_] dst src fuel = some (t, len', dst') ∧
      t.count.toNat = min src.size (dst.size - at_.toNat) ∧
      t.status = (if src.size ≤ dst.size - at_.toNat then Status.Ready else Status.End) ∧
      t.cause = 0 ∧
      len'.size = 1 ∧ (len'.getD 0 0).toNat = at_.toNat + t.count.toNat ∧
      dst'.size = dst.size ∧
      ∀ k, dst'.getD k 0 =
        if at_.toNat ≤ k ∧ k < at_.toNat + t.count.toNat
        then src.getD (k - at_.toNat) 0 else dst.getD k 0 := by
  have hs := toUInt32_toNat_of_lt _ hsrc
  have hd := toUInt32_toNat_of_lt _ hdst
  have valid : at_ ≤ dst.size.toUInt32 := by change at_.toNat ≤ dst.size.toUInt32.toNat; omega
  let tail := dst.extract at_.toNat dst.size
  have ts : tail.size = dst.size - at_.toNat := by simp [tail]
  obtain ⟨n, out, hc, hn, ho, hget⟩ := copy_prefix_spec tail src fuel
    (by omega) hsrc (by simpa only [ts, Nat.min_comm] using hf)
  rw [ts, Nat.min_comm] at hn
  let pre := dst.extract 0 at_.toNat
  have ps : pre.size = at_.toNat := by simp [pre, Nat.min_eq_left hat]
  have total : at_.toNat + out.size = dst.size := by omega
  have moved : (at_ + n).toNat = at_.toNat + n.toNat := by
    rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have fits : n = src.size.toUInt32 ↔ src.size ≤ dst.size - at_.toNat := by
    rw [← UInt32.toNat_inj, hs, hn]; omega
  let status := if src.size ≤ dst.size - at_.toNat then Status.Ready else Status.End
  refine ⟨⟨n, status, 0⟩, #[at_ + n], pre ++ out, ?_, hn, rfl, rfl, rfl, moved, ?_, ?_⟩
  · have pos : (#[at_] : Array UInt32).getD 0 0 = at_ := rfl
    dsimp only [tail] at hc
    simp only [write, pos, hd, hc]
    by_cases h : src.size ≤ dst.size - at_.toNat
    · simp [valid, total, pre, fits.mpr h, status, h, ready]
    · have short : n ≠ src.size.toUInt32 := fun e => h (fits.mp e)
      simp [valid, total, pre, short, status, h, ended]
  · rw [Array.size_append, ps, total]
  · intro k
    change (pre ++ out).getD k 0 = if at_.toNat ≤ k ∧ k < at_.toNat + n.toNat then _ else _
    by_cases before : k < at_.toNat
    · simp only [Array.getD_eq_getD_getElem?, Array.getElem?_append_left (ps ▸ before : k < pre.size)]
      simp only [pre, Array.getElem?_extract, Nat.min_eq_left hat, Nat.sub_zero, if_pos before, Nat.zero_add, if_neg (show ¬ (at_.toNat ≤ k ∧ k < at_.toNat + n.toNat) by omega)]
    · rw [Array.getD_eq_getD_getElem?, Array.getElem?_append_right (by omega),
          ← Array.getD_eq_getD_getElem?, ps, hget]
      by_cases inside : k < at_.toNat + n.toNat
      · rw [if_pos (by omega), if_pos (by omega)]
      · rw [if_neg (by omega), if_neg (by omega)]
        simp only [tail, Array.getD_eq_getD_getElem?, Array.getElem?_extract, Nat.min_self]
        split <;> rename_i hk
        · rw [Nat.add_sub_of_le (by omega)]
        · rw [Array.getElem?_eq_none (by omega)]

-- Relate the checked full-transfer window to ordinary offset arithmetic.
private theorem positioned_window (offset : UInt64) (capacity width fuel : Nat)
    (hc : capacity < 2^32) (hw : width < 2^32) :
    ∃ a, bounded_request offset capacity.toUInt32 fuel = some a ∧
      a.toNat = min offset.toNat capacity ∧
      (width.toUInt32 ≤ capacity.toUInt32 - a ↔ width ≤ capacity - offset.toNat) ∧
      (width ≤ capacity - offset.toNat → (a + width.toUInt32).toNat = a.toNat + width) := by
  obtain ⟨a, clamp, ha⟩ := bounded_request_min offset capacity.toUInt32 fuel
  have cap := toUInt32_toNat_of_lt _ hc
  have w := toUInt32_toNat_of_lt _ hw
  rw [cap] at ha
  have valid : a ≤ capacity.toUInt32 := UInt32.le_iff_toNat_le.mpr (by omega)
  refine ⟨a, clamp, ha, ?_, ?_⟩
  · rw [UInt32.le_iff_toNat_le, UInt32.toNat_sub_of_le _ _ valid, cap, w]
    omega
  · intro fits
    rw [UInt32.toNat_add, w, Nat.mod_eq_of_lt (by omega)]

/-- Positioned reads report the exact available prefix for every u64 offset.
All bytes after the transferred prefix retain their original values. -/
theorem read_at_spec (offset : UInt64) (src dst : Array UInt8) (fuel : Nat)
    (hs : src.size < 2^32) (hd : dst.size < 2^32)
    (enough : min dst.size (src.size - offset.toNat) < fuel) :
    ∃ t out, read_at src dst offset fuel = some (t, out) ∧
      t.count.toNat = min dst.size (src.size - offset.toNat) ∧
      t.status = (if dst.size ≤ src.size - offset.toNat then Status.Ready else Status.End) ∧
      t.cause = 0 ∧ out.size = dst.size ∧ ∀ k, out.getD k 0 =
        if k < t.count.toNat then src.getD (offset.toNat + k) 0 else dst.getD k 0 := by
  obtain ⟨a, clamp, ha, guard, stop⟩ := positioned_window offset src.size dst.size fuel hs hd
  have left : src.size - a.toNat = src.size - offset.toNat := by omega
  by_cases fits : dst.size ≤ src.size - offset.toNat
  · have endFits : a.toNat + dst.size ≤ src.size := by omega
    let window := src.extract a.toNat (a.toNat + dst.size)
    have width : window.size = dst.size := by simp only [window, Array.size_extract]; omega
    obtain ⟨n, out, run, hn, size, bytes⟩ := copy_prefix_spec dst window fuel hd (by omega) (by omega)
    refine ⟨⟨n, .Ready, 0⟩, out, ?_, by change n.toNat = _; omega, by simp [fits], rfl, size, fun k => ?_⟩
    · dsimp only [window] at run
      simp only [read_at, clamp, bind, Option.bind, pure, Pure.pure, decide_eq_true (guard.mpr fits),
        if_true, stop fits, run, ready]
    · rw [bytes]
      by_cases hk : k < n.toNat
      · have same : a.toNat = offset.toNat := by omega
        have get : window.getD k 0 = src.getD (a.toNat + k) 0 := by
          simp only [window, Array.getD_eq_getD_getElem?, Array.getElem?_extract,
            Nat.min_eq_left endFits, if_pos (show k < a.toNat + dst.size - a.toNat by omega)]
        simp [hk, get, same]
      · simp [hk]
  · obtain ⟨t, pos, out, run, hn, status, cause, _, _, size, bytes⟩ :=
      read_spec a src dst fuel hs hd (by omega) (by rwa [left])
    rw [left] at hn status
    refine ⟨t, out, by simp [read_at, clamp, guard, fits, run], hn, status, cause, size, fun k => ?_⟩
    rw [bytes]
    split <;> rename_i hk
    · rw [show a.toNat = offset.toNat by omega]
    · rfl

/-- Positioned writes commit only the intersection of the offered bytes with
the fixed destination, even when the offset exceeds the u32 address range. -/
theorem write_at_spec (offset : UInt64) (dst src : Array UInt8) (fuel : Nat)
    (hs : src.size < 2^32) (hd : dst.size < 2^32)
    (enough : min src.size (dst.size - offset.toNat) < fuel) :
    ∃ t out, write_at dst src offset fuel = some (t, out) ∧
      t.count.toNat = min src.size (dst.size - offset.toNat) ∧
      t.status = (if src.size ≤ dst.size - offset.toNat then Status.Ready else Status.End) ∧
      t.cause = 0 ∧ out.size = dst.size ∧ ∀ k, out.getD k 0 =
        if offset.toNat ≤ k ∧ k < offset.toNat + t.count.toNat
        then src.getD (k - offset.toNat) 0 else dst.getD k 0 := by
  obtain ⟨a, clamp, ha, guard, stop⟩ := positioned_window offset dst.size src.size fuel hd hs
  have left : dst.size - a.toNat = dst.size - offset.toNat := by omega
  by_cases fits : src.size ≤ dst.size - offset.toNat
  · have endFits : a.toNat + src.size ≤ dst.size := by omega
    let window := dst.extract a.toNat (a.toNat + src.size)
    have width : window.size = src.size := by simp only [window, Array.size_extract]; omega
    obtain ⟨n, block, run, hn, hb, bytes⟩ := copy_prefix_spec window src fuel (by omega) hs (by omega)
    let pre := dst.extract 0 a.toNat
    let tail := dst.extract (a.toNat + block.size) dst.size
    have hp : pre.size = a.toNat := by simp only [pre, Array.size_extract]; omega
    have total : (pre ++ block).size = a.toNat + n.toNat := by rw [Array.size_append]; omega
    refine ⟨⟨n, .Ready, 0⟩, pre ++ block ++ tail, ?_, by change n.toNat = _; omega, by simp [fits], rfl, ?_, fun k => ?_⟩
    · dsimp only [window] at run
      simp only [write_at, clamp, bind, Option.bind, pure, Pure.pure, decide_eq_true (guard.mpr fits),
        if_true, stop fits, run, ready, pre, tail]
    · simp only [Array.size_append, tail, Array.size_extract, hp]; omega
    · change (pre ++ block ++ tail).getD k 0 = if offset.toNat ≤ k ∧ k < offset.toNat + n.toNat then _ else _
      by_cases before : k < a.toNat
      · rw [if_neg (by omega)]
        simp only [Array.getD_eq_getD_getElem?, Array.getElem?_append_left (show k < (pre ++ block).size by omega),
          Array.getElem?_append_left (show k < pre.size by omega), pre, Array.getElem?_extract,
          Nat.min_eq_left (show a.toNat ≤ dst.size by omega), Nat.sub_zero, if_pos before, Nat.zero_add]
      · by_cases inside : k < (pre ++ block).size
        · have same : a.toNat = offset.toNat := by omega
          rw [if_pos (by omega), Array.getD_eq_getD_getElem?, Array.getElem?_append_left inside,
            Array.getElem?_append_right (by omega), ← Array.getD_eq_getD_getElem?, bytes,
            if_pos (by omega), hp, same]
        · rw [if_neg (by omega), Array.getD_eq_getD_getElem?, Array.getElem?_append_right (by omega)]
          simp only [tail, Array.getElem?_extract, Nat.min_self, total]
          split
          · rw [show a.toNat + block.size + (k - (a.toNat + n.toNat)) = k by omega]
            rw [Array.getD_eq_getD_getElem?]
          · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]
  · obtain ⟨t, pos, out, run, hn, status, cause, _, _, size, bytes⟩ :=
      write_spec a dst src fuel hs hd (by omega) (by rwa [left])
    rw [left] at hn status
    refine ⟨t, out, by simp [write_at, clamp, guard, fits, run], hn, status, cause, size, fun k => ?_⟩
    rw [bytes]
    by_cases inRange : offset.toNat ≤ dst.size
    · rw [show a.toNat = offset.toNat by omega]
    · rw [if_neg (by omega), if_neg (by omega)]

/-! ## `read_full` against a source that makes no progress -/

/-- Termination under an adversarial source: against a source that reports
`Ready` and delivers nothing, `read_full` makes one request and stops with
no bytes read, the stall named, and the destination unchanged. Two fuel
steps suffice for any length. -/
theorem read_full_stalled_stalls (dst : Array UInt8) (fuel : Nat)
    (hne : 0 < dst.size) (hsmall : dst.size < 2 ^ 32) :
    drive_read_full_stalled dst (fuel + 2) =
      some ({ done := 0, goal := dst.size.toUInt32, status := .Stalled, cause := 0 }, dst) := by
  have hsz := toUInt32_toNat_of_lt _ hsmall
  have hpos : (0 : UInt32) < dst.size.toUInt32 := by
    show (0 : UInt32).toNat < dst.size.toUInt32.toNat
    rw [hsz]
    exact hne
  have hwhole : dst.extract 0 dst.size = dst := by simp
  simp [drive_read_full_stalled, oak_apply__read_ufull__from__drive_ustalls,
    oak_apply__read_ufull__from__drive_ustalls.loop1, begin, pending_eq,
    drive_stalls, ready, advance_eq, hpos, hsz, hwhole]

/-- An empty destination asks nothing of the source. -/
theorem read_full_stalled_empty (fuel : Nat) :
    drive_read_full_stalled #[] (fuel + 1) =
      some ({ done := 0, goal := 0, status := .Ready, cause := 0 }, #[]) := by
  simp [drive_read_full_stalled, oak_apply__read_ufull__from__drive_ustalls,
    oak_apply__read_ufull__from__drive_ustalls.loop1, begin, pending_eq]

/-! ## `read_full` against a source that fills every request -/

private theorem fills_loop_size (fuel : Nat) :
    ∀ (d : Array UInt8) (i : UInt32),
      d.size < 2 ^ 32 → i.toNat ≤ d.size → d.size - i.toNat < fuel →
      ∃ d' i', drive_fills.loop1 d i fuel = some (d', i') ∧ d'.size = d.size := by
  induction fuel with
  | zero => intro d i _ _ hf; omega
  | succ fuel ih =>
    intro d i hsmall hi hf
    unfold drive_fills.loop1
    have hsz := toUInt32_toNat_of_lt _ hsmall
    by_cases hlt : i.toNat < d.size
    · have hc : decide (i < d.size.toUInt32) = true := by
        apply decide_eq_true
        show i.toNat < d.size.toUInt32.toNat
        rw [hsz]
        exact hlt
      simp only [hc, ↓reduceIte]
      have hi1 : (i + 1).toNat = i.toNat + 1 := by
        rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 by decide]
        exact Nat.mod_eq_of_lt (by omega)
      obtain ⟨d', i', heq, hsize⟩ := ih (d.setIfInBounds i.toNat 7) (i + 1)
        (by simpa only [Array.size_setIfInBounds] using hsmall)
        (by simp only [Array.size_setIfInBounds]; omega)
        (by simp only [Array.size_setIfInBounds]; omega)
      exact ⟨d', i', heq, by simpa only [Array.size_setIfInBounds] using hsize⟩
    · have hc : decide (i < d.size.toUInt32) = false := by
        apply decide_eq_false
        show ¬ i.toNat < d.size.toUInt32.toNat
        rw [hsz]
        exact hlt
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      exact ⟨d, i, rfl, rfl⟩

private theorem fills_spec (d : Array UInt8) (fuel : Nat) (hsmall : d.size < 2 ^ 32)
    (hf : d.size < fuel) :
    ∃ d', drive_fills d fuel =
        some ({ count := d.size.toUInt32, status := .Ready, cause := 0 }, d') ∧
      d'.size = d.size := by
  obtain ⟨d', i', heq, hsize⟩ := fills_loop_size fuel d 0 hsmall (by simp) (by simpa using hf)
  exact ⟨d', by simp [drive_fills, heq, ready, hsize], hsize⟩

/-- Against a source that fills every request, `read_full` returns exactly
the requested count after one request, and the bytes written through the
request's window are the destination's: its length is unchanged. -/
theorem read_full_filled_complete (dst : Array UInt8) (fuel : Nat)
    (hsmall : dst.size < 2 ^ 32) (hf : dst.size ≤ fuel) :
    ∃ dst', drive_read_full_filled dst (fuel + 2) =
        some ({ done := dst.size.toUInt32, goal := dst.size.toUInt32,
                status := .Ready, cause := 0 }, dst') ∧
      dst'.size = dst.size := by
  have hsz := toUInt32_toNat_of_lt _ hsmall
  by_cases hne : 0 < dst.size
  · have hpos : (0 : UInt32) < dst.size.toUInt32 := by
      show (0 : UInt32).toNat < dst.size.toUInt32.toNat
      rw [hsz]
      exact hne
    have hnz : dst.size.toUInt32 ≠ 0 := by
      intro h0
      rw [h0] at hpos
      exact UInt32.not_lt_zero hpos
    have hirr : ¬ dst.size.toUInt32 < dst.size.toUInt32 := UInt32.lt_irrefl _
    have hwhole : dst.extract 0 dst.size = dst := by simp
    obtain ⟨d', hd', hsize⟩ := fills_spec dst (fuel + 1) hsmall (by omega)
    refine ⟨d', ?_, hsize⟩
    simp [drive_read_full_filled, oak_apply__read_ufull__from__drive_ufills,
      oak_apply__read_ufull__from__drive_ufills.loop1, begin, pending_eq,
      advance_eq, hpos, hsz, hwhole, hd', hsize, hnz, hirr]
  · have h0 : dst.size = 0 := by omega
    refine ⟨dst, ?_, rfl⟩
    simp [drive_read_full_filled, oak_apply__read_ufull__from__drive_ufills,
      oak_apply__read_ufull__from__drive_ufills.loop1, begin, pending_eq, h0]

end Oak.Stdlib.Stream
