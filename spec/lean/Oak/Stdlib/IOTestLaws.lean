import Oak.Stdlib.IOTestExtracted
import Oak.Stdlib.BytesLaws

namespace Oak.Stdlib.IOTest

/-- The smaller of the request and the instruction's byte budget is offered.
Only a Ready reply converts a shortage of backing storage into EOF. -/
def response (op : Transfer) (request available : UInt32) : Transfer :=
  let offered := min op.count request
  let n := min offered available
  if op.status = .Ready ∧ available < offered then ⟨n, .End, 0⟩
  else { op with count := n }

theorem reply_eq (op : Transfer) (request available : UInt32) (fuel : Nat) :
    reply op request available fuel = some (response op request available) := by
  have smaller (a b : UInt32) : (if a < b then a else b) = min a b := by
    rw [Std.min_eq_if]
    split <;> split <;> apply UInt32.toNat_inj.mp <;>
      simp_all only [UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le] <;> omega
  have short (a b : UInt32) : min a b < a ↔ b < a := by
    rw [Std.min_eq_if]
    split <;> simp_all only [UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le] <;> omega
  unfold reply response
  simp only [decide_eq_true_eq, smaller]
  cases op.status <;> by_cases h : available < min op.count request <;> simp [is_ready, ended, short, h]

theorem response_count (op : Transfer) (request available : UInt32) :
    (response op request available).count = min (min op.count request) available := by
  dsimp only [response]
  split <;> rfl

/-- Empty requests and a previously ended stream leave both counters alone.
An empty request has priority over EOF, even after a scripted early end. -/
theorem next_idle (s : Script) (plan : Array Transfer) (request capacity : UInt32) (fuel : Nat)
    (pos : s.position ≤ capacity) (step : s.step ≤ plan.size.toUInt32)
    (idle : request = 0 ∨ s.ended = true) :
    next_transfer #[s] plan request capacity fuel =
      some (if request = 0 then ⟨0, .Ready, 0⟩ else ⟨0, .End, 0⟩, #[s]) := by
  by_cases h : request = 0
  · simp [next_transfer, h, pos, step, ready]
  · simp [next_transfer, h, pos, step, idle.resolve_left h, ended]

/-- A live call uses exactly one instruction if one remains, then advances
the byte position by the reported count and remembers exactly EOF. -/
theorem next_live (s : Script) (plan : Array Transfer) (request capacity : UInt32) (fuel : Nat)
    (pos : s.position ≤ capacity) (step : s.step ≤ plan.size.toUInt32)
    (req : request ≠ 0) (live : s.ended = false) :
    let scripted := s.step < plan.size.toUInt32
    let op := if scripted then plan.getD s.step.toNat default else ⟨request, .Ready, 0⟩
    let t := response op request (capacity - s.position)
    next_transfer #[s] plan request capacity fuel =
      some (t, #[⟨s.position + t.count, if scripted then s.step + 1 else s.step,
        decide (t.status = .End)⟩]) := by
  have stop (st : Status) : (match st with | .End => true | _ => false) = decide (st = .End) := by
    cases st <;> rfl
  by_cases h : s.step < plan.size.toUInt32 <;>
    simp [next_transfer, pos, step, req, live, h, ready, reply_eq] <;> exact stop _

/-- The new position in a live call counts ordinary natural-number bytes,
with no wrapping even at the largest representable capacity. -/
theorem position_bound (s : Script) (op : Transfer) (request capacity : UInt32)
    (valid : s.position ≤ capacity) :
    let t := response op request (capacity - s.position)
    (s.position + t.count).toNat = s.position.toNat + t.count.toNat ∧
    s.position.toNat + t.count.toNat ≤ capacity.toNat := by
  have hc := capacity.toNat_lt
  have held : (response op request (capacity - s.position)).count ≤ capacity - s.position := by
    rw [response_count]; exact Std.min_le_right
  change (response op request (capacity - s.position)).count.toNat ≤ (capacity - s.position).toNat at held
  rw [UInt32.toNat_sub_of_le _ _ valid] at held
  change s.position.toNat ≤ capacity.toNat at valid
  dsimp only
  rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]
  exact ⟨rfl, by omega⟩

/-- The byte interval selected by any valid call is exactly the reported
prefix, fits the backing storage, and fits the consumer's request. -/
theorem moved (s : Script) (plan : Array Transfer) (request capacity : UInt32) (fuel : Nat)
    (pos : s.position ≤ capacity) (pc : s.step ≤ plan.size.toUInt32) :
    ∃ t s', next_transfer #[s] plan request capacity fuel = some (t, #[s']) ∧
      s'.position.toNat = s.position.toNat + t.count.toNat ∧ s'.position ≤ capacity ∧
      t.count ≤ request := by
  by_cases idle : request = 0 ∨ s.ended = true
  · have h := next_idle s plan request capacity fuel pos pc idle
    split at h <;> exact ⟨_, _, h, by simp, pos, by simp⟩
  · have req : request ≠ 0 := fun h => idle (Or.inl h)
    have live : s.ended = false := by cases h : s.ended <;> simp_all
    let op : Transfer := if s.step < plan.size.toUInt32 then plan.getD s.step.toNat default
                         else ⟨request, .Ready, 0⟩
    obtain ⟨add, bound⟩ := position_bound s op request capacity pos
    refine ⟨_, _, next_live s plan request capacity fuel pos pc req live, add, ?_, ?_⟩
    · change (s.position + (response op request _).count).toNat ≤ capacity.toNat
      omega
    · rw [response_count]
      exact Std.le_trans Std.min_le_left Std.min_le_right

private theorem nat_u32 (n : Nat) (h : n < 2^32) : n.toUInt32.toNat = n := Nat.mod_eq_of_lt h

/-- The inlined bytes.copy_into agrees with the bytes package on all fitting
prefixes. Its loop is identical in the two extractions. -/
private theorem copy_prefix (dst src : Array UInt8) (fuel : Nat) (fits : src.size ≤ dst.size)
    (small : dst.size < 2^32) (budget : src.size < fuel) :
    copy_into dst src fuel = some (.Ok src.size.toUInt32, src ++ dst.extract src.size dst.size) := by
  obtain ⟨out, copied, sz, atByte⟩ := Bytes.copy_into_spec dst src fuel small fits budget
  have room : ¬dst.size.toUInt32 < src.size.toUInt32 := by
    rw [UInt32.lt_iff_toNat_lt, nat_u32 _ small, nat_u32 _ (by omega)]; omega
  have loops (d : Array UInt8) (i : UInt32) (f : Nat) :
      copy_into.loop1 d src src.size.toUInt32 i f = Bytes.copy_into.loop1 d src src.size.toUInt32 i f := by
    induction f generalizing d i with
    | zero => rfl
    | succ f ih => simp only [copy_into.loop1, Bytes.copy_into.loop1]; split <;> simp [ih]
  have content : out = src ++ dst.extract src.size dst.size := by
    apply Array.ext
    · simp; omega
    · intro i hi hj
      have eq := atByte i
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi] at eq
      by_cases hs : i < src.size
      · simpa [hs, Array.getD_eq_getD_getElem?, Array.getElem_append_left hs] using eq
      · have hd : i < dst.size := by omega
        simp [hs, Array.getD_eq_getD_getElem?, hd] at eq
        rw [Array.getElem_append_right (by omega), Array.getElem_extract]
        simpa only [Nat.add_sub_of_le (by omega : src.size ≤ i)] using eq
  subst out
  cases h : Bytes.copy_into.loop1 dst src src.size.toUInt32 0 fuel with
  | none => simp [Bytes.copy_into, room, h] at copied
  | some v => obtain ⟨d, i⟩ := v; simpa [copy_into, loops, Bytes.copy_into, room, h] using copied

/-- A read writes exactly the reported input bytes at the front of dst.
All other destination bytes survive, including on a partial stop. -/
theorem read_prefix (s : Script) (plan : Array Transfer) (input dst : Array UInt8) (fuel : Nat)
    (pos : s.position.toNat ≤ input.size) (pc : s.step ≤ plan.size.toUInt32)
    (hi : input.size < 2^32) (hd : dst.size < 2^32) (budget : dst.size < fuel) :
    ∃ t s', read #[s] plan input dst fuel = some (t, #[s'],
        input.extract s.position.toNat s'.position.toNat ++ dst.extract t.count.toNat dst.size) ∧
      s'.position.toNat = s.position.toNat + t.count.toNat := by
  obtain ⟨t, s', h, distance, bound, fits⟩ := moved s plan dst.size.toUInt32 input.size.toUInt32 fuel
    (by change s.position.toNat ≤ input.size.toUInt32.toNat; rwa [nat_u32 _ hi]) pc
  change s'.position.toNat ≤ input.size.toUInt32.toNat at bound
  change t.count.toNat ≤ dst.size.toUInt32.toNat at fits
  rw [nat_u32 _ hi] at bound
  rw [nat_u32 _ hd] at fits
  let chunk := input.extract s.position.toNat s'.position.toNat
  have size : chunk.size = t.count.toNat := by simp [chunk, Nat.min_eq_left bound]; omega
  have copied := copy_prefix dst chunk fuel (by omega) hd (by omega)
  refine ⟨t, s', ?_, distance⟩
  dsimp only [chunk] at copied size
  simp [read, h, copied, size]

/-- A write fills exactly its selected interval. Bytes before and after the
reported prefix in the capture buffer are unchanged. -/
theorem write_prefix (s : Script) (plan : Array Transfer) (capture src : Array UInt8) (fuel : Nat)
    (pos : s.position.toNat ≤ capture.size) (pc : s.step ≤ plan.size.toUInt32)
    (hc : capture.size < 2^32) (hs : src.size < 2^32) (budget : src.size < fuel) :
    ∃ t s', write #[s] plan capture src fuel = some (t, #[s'],
        capture.extract 0 s.position.toNat ++ src.extract 0 t.count.toNat ++
          capture.extract s'.position.toNat capture.size) ∧
      s'.position.toNat = s.position.toNat + t.count.toNat := by
  obtain ⟨t, s', h, distance, bound, fits⟩ := moved s plan src.size.toUInt32 capture.size.toUInt32 fuel
    (by change s.position.toNat ≤ capture.size.toUInt32.toNat; rwa [nat_u32 _ hc]) pc
  change s'.position.toNat ≤ capture.size.toUInt32.toNat at bound
  change t.count.toNat ≤ src.size.toUInt32.toNat at fits
  rw [nat_u32 _ hc] at bound
  rw [nat_u32 _ hs] at fits
  let window := capture.extract s.position.toNat s'.position.toNat
  let chunk := src.extract 0 t.count.toNat
  have ws : window.size = t.count.toNat := by simp [window, Nat.min_eq_left bound]; omega
  have cs : chunk.size = t.count.toNat := by simp [chunk, Nat.min_eq_left fits]
  have copied := copy_prefix window chunk fuel (by omega) (by omega) (by omega)
  have exactCopy : copy_into window chunk fuel = some (.Ok chunk.size.toUInt32, chunk) := by
    have empty : window.extract chunk.size window.size = #[] :=
      Array.extract_eq_empty_of_le (by rw [cs, ws]; simp)
    simpa [empty] using copied
  refine ⟨t, s', ?_, distance⟩
  dsimp only [chunk, window] at exactCopy cs
  simp [write, h, exactCopy, cs, ← distance]

end Oak.Stdlib.IOTest
