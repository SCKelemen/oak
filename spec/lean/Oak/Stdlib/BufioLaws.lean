import Std.Tactic.BVDecide
import Oak.Stdlib.BufioExtracted
import Oak.Stdlib.BytesLaws

namespace Oak.Stdlib.Bufio

-- Both packages extract the same bytes.find loop. Their generated option
-- types live in different namespaces.
private theorem search_at (a : Array UInt8) (k : UInt32) (fuel : Nat)
    (hk : k ≤ a.size.toUInt32) (pre : ∀ j : UInt32, j < k → a.getD j.toNat 0 ≠ 10)
    (stop : k = a.size.toUInt32 ∨ a.getD k.toNat 0 = 10) (budget : k.toNat < fuel) :
    find a 10 fuel = some (if k == a.size.toUInt32 then .None else .Some k) := by
  have h := Bytes.find_at_stop a 10 k fuel hk pre stop budget
  have loops1 (n : UInt32) (target : Vector UInt8 16) (i : UInt32) (f : Nat) :
      find.loop1 a n target i f = Bytes.find.loop1 a n target i f := by
    induction f generalizing i with
    | zero => rfl
    | succ f ih => simp only [find.loop1, Bytes.find.loop1]; split <;> simp [ih]
  have loops2 (n i : UInt32) (f : Nat) :
      find.loop2 a 10 n i f = Bytes.find.loop2 a 10 n i f := by
    induction f generalizing i with
    | zero => rfl
    | succ f ih => simp only [find.loop2, Bytes.find.loop2]; split <;> simp [ih]
  cases hr : Bytes.find.loop1 a a.size.toUInt32 (Simd.Bytes16.splat 10) 0 fuel with
  | none => simp [Bytes.find, hr] at h
  | some j =>
    cases hr2 : Bytes.find.loop2 a 10 a.size.toUInt32 j fuel with
    | none => simp [Bytes.find, hr, hr2] at h
    | some j2 =>
      by_cases hj : j2 = a.size.toUInt32 <;> by_cases he : k = a.size.toUInt32 <;>
        simp_all [find, Bytes.find]

private theorem u32_nat (n : Nat) (h : n < 2^32) : n.toUInt32.toNat = n := by
  exact Nat.mod_eq_of_lt h

/-- The token occupies the bytes preceding the delimiter, with one trailing CR removed. -/
def tokenAt (src : Array UInt8) (stop advance : Nat) : Split :=
  .Token ⟨(if stop > 0 ∧ src.getD (stop - 1) 0 = 13 then stop - 1 else stop).toUInt32,
    advance.toUInt32⟩

private theorem line_eq (s : Array UInt8) (k next fuel : Nat) (fits : k < 2^32) :
    line s k.toUInt32 next.toUInt32 fuel = some (tokenAt s k next) := by
  cases k with
  | zero => simp [line, tokenAt]
  | succ k =>
    have pred : (k+1).toUInt32 - 1 = k.toUInt32 := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_sub_of_le _ _ (by change (1 : Nat) ≤ (k+1).toUInt32.toNat; rw [u32_nat _ fits]; omega),
        u32_nat _ fits, u32_nat _ (by omega)]
      rfl
    have pos : (0 : UInt32) < (k+1).toUInt32 := by
      change 0 < (k+1).toUInt32.toNat
      rw [u32_nat _ fits]; omega
    unfold line tokenAt
    simp only [pos, decide_true, Bool.true_and, pred, u32_nat k (by omega), Nat.succ_sub_one,
      Nat.zero_lt_succ, true_and]
    by_cases h : s.getD k 0 = 13 <;> simp only [h, beq_self_eq_true, if_true, if_false,
      beq_iff_eq, pure, Pure.pure]

/-- For every representable buffer, scanning from start returns the first LF
after that offset, or exactly the incomplete/EOF outcome if no LF remains.
Fuel is proportional to the unsearched suffix through the first delimiter. -/
private theorem finish_at (s : Array UInt8) (start k fuel : Nat) (eof : Bool)
    (fits : s.size < 2^32) (hs : start ≤ k) (hk : k ≤ s.size)
    (pre : ∀ i, start ≤ i → i < k → s.getD i 0 ≠ 10)
    (stop : k = s.size ∨ s.getD k 0 = 10) (budget : k - start < fuel) :
    finish_scan s start.toUInt32 eof fuel = some
      (if k < s.size then tokenAt s k (k+1)
       else if !eof then .NeedMore ⟨s.size.toUInt32⟩
       else if k = 0 then .End else tokenAt s k k) := by
  let tail := s.extract start s.size
  have sz : tail.size = s.size - start := by simp [tail]
  have get (i : Nat) (h : start + i < s.size) : tail.getD i 0 = s.getD (start + i) 0 := by
    rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_extract, if_pos (by omega)]
  have st := u32_nat start (by omega)
  have sn := u32_nat s.size fits
  have kn := u32_nat (k-start) (by omega)
  have tn := u32_nat tail.size (by omega)
  have hit := search_at tail (k-start).toUInt32 fuel
    (by change (k-start).toUInt32.toNat ≤ tail.size.toUInt32.toNat; omega)
    (by intro j hj; change j.toNat < (k-start).toUInt32.toNat at hj
        rw [get _ (by omega)]; apply pre <;> omega)
    (by rcases stop with he | he
        · left; simp [he, sz]
        · by_cases last : k = s.size
          · left; simp [last, sz]
          · right; rw [kn, get _ (by omega), Nat.add_sub_of_le hs]; exact he)
    (by omega)
  have add : start.toUInt32 + (k-start).toUInt32 = k.toUInt32 := by
    change UInt32.ofNat start + UInt32.ofNat (k-start) = UInt32.ofNat k
    rw [← UInt32.ofNat_add, Nat.add_sub_of_le hs]
  unfold finish_scan
  simp only [st, sn]
  change ((find tail 10 fuel).bind _) = _
  by_cases last : k = s.size
  · subst k
    simp only [sz, beq_self_eq_true, if_true] at hit
    rw [hit]
    by_cases empty : s.size = 0
    · cases eof <;> simp [empty]
    · have ne : s.size.toUInt32 ≠ 0 := fun h => empty (by simpa [h] using sn.symm)
      cases eof <;> simp [empty, ne, line_eq, fits]
  · have lt : k < s.size := by omega
    have neq : (k-start).toUInt32 ≠ tail.size.toUInt32 := by
      intro eq; rw [eq] at kn; omega
    simp only [beq_iff_eq, neq, if_false] at hit
    rw [hit]
    have next : k.toUInt32 + 1 = (k+1).toUInt32 := (UInt32.ofNat_add k 1).symm
    simpa only [bind, Option.bind, pure, Pure.pure, add, next, if_pos lt] using
      line_eq s k (k+1) fuel (by omega)

/-- The word test detects exactly the presence of LF for all 2^64 lane combinations. -/
theorem word_lf (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) (fuel : Nat) :
    has_lf ((b0.toUInt64 <<< (0 : UInt64)) ||| (b1.toUInt64 <<< (8 : UInt64)) |||
      (b2.toUInt64 <<< (16 : UInt64)) ||| (b3.toUInt64 <<< (24 : UInt64)) |||
      (b4.toUInt64 <<< (32 : UInt64)) ||| (b5.toUInt64 <<< (40 : UInt64)) |||
      (b6.toUInt64 <<< (48 : UInt64)) ||| (b7.toUInt64 <<< (56 : UInt64))) fuel =
      some ((b0 == 10) || (b1 == 10) || (b2 == 10) || (b3 == 10) || (b4 == 10) || (b5 == 10) || (b6 == 10) || (b7 == 10)) := by
  unfold has_lf
  apply congrArg some
  simp only [bne]
  bv_decide

private def anyLF (s : Array UInt8) (i : UInt32) : Bool :=
  (s.getD (i+0).toNat 0 == 10) || (s.getD (i+1).toNat 0 == 10) ||
  (s.getD (i+2).toNat 0 == 10) || (s.getD (i+3).toNat 0 == 10) ||
  (s.getD (i+4).toNat 0 == 10) || (s.getD (i+5).toNat 0 == 10) ||
  (s.getD (i+6).toNat 0 == 10) || (s.getD (i+7).toNat 0 == 10)

private theorem clear_lane (s : Array UInt8) (i : UInt32) (off : Nat) (small : off < 8)
    (fits : i.toNat + 8 < 2^32) (clear : anyLF s i = false) : s.getD (i.toNat + off) 0 ≠ 10 := by
  simp only [anyLF, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at clear
  simp only [UInt32.toNat_add, UInt32.reduceToNat] at clear
  have nowrap (d : Nat) (h : d < 8) : (i.toNat+d) % (2^32) = i.toNat+d := Nat.mod_eq_of_lt (by omega)
  simp (disch := decide) only [nowrap] at clear
  have indexes : off = 0 ∨ off = 1 ∨ off = 2 ∨ off = 3 ∨ off = 4 ∨ off = 5 ∨ off = 6 ∨ off = 7 := by omega
  obtain ⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩ := clear
  rcases indexes with h|h|h|h|h|h|h|h <;> subst off <;> assumption

private theorem room_nat (n w : Nat) (i : UInt32) (hn : n < 2^32) (hw : w < 2^32)
    (h : w.toUInt32 ≤ n.toUInt32) (space : i ≤ n.toUInt32 - w.toUInt32) :
    i.toNat + w ≤ n := by
  change i.toNat ≤ (n.toUInt32 - w.toUInt32).toNat at space
  rw [UInt32.toNat_sub_of_le _ _ h, u32_nat _ hn, u32_nat _ hw] at space
  change w.toUInt32.toNat ≤ n.toUInt32.toNat at h
  rw [u32_nat _ hw, u32_nat _ hn] at h
  omega

/-- A successful block test covers 64 in-bounds bytes, each different from LF. -/
theorem clear_block_lanes (s : Array UInt8) (i : UInt32) (f : Nat) (fits : s.size < 2^32)
    (clear : clear_block s i f = some true) :
    i.toNat + 64 ≤ s.size ∧ ∀ off < 64, s.getD (i.toNat + off) 0 ≠ 10 := by
  unfold clear_block at clear
  by_cases room : 64 ≤ s.size.toUInt32 ∧ i ≤ s.size.toUInt32 - 64
  · have bound := room_nat s.size 64 i fits (by decide) room.1 room.2
    refine ⟨bound, ?_⟩
    simp [room.1, room.2, Simd.Bytes16.any, Vector.any_eq_false] at clear
    intro off h
    have lanes := clear (off % 16) (Nat.mod_lt _ (by decide))
    have nowrap (n : Nat) (hn : n < 64) : (i.toNat + n) % (2^32) = i.toNat + n :=
      Nat.mod_eq_of_lt (by omega)
    simp (disch := decide) [Simd.Bytes16.orMask, Simd.Bytes16.eqMask, Simd.Bytes16.load,
      Simd.Bytes16.splat, UInt32.toNat_add, nowrap] at lanes
    have offsets : off = off % 16 ∨ off = 16 + off % 16 ∨ off = 32 + off % 16 ∨
        off = 48 + off % 16 := by omega
    rw [Array.getD_eq_getD_getElem?]
    rcases offsets with eq | eq | eq | eq
    · exact (show i.toNat + off % 16 = i.toNat + off by omega) ▸ lanes.1.1
    · exact (show i.toNat + 16 + off % 16 = i.toNat + off by omega) ▸ lanes.1.2
    · exact (show i.toNat + 32 + off % 16 = i.toNat + off by omega) ▸ lanes.2.1
    · exact (show i.toNat + 48 + off % 16 = i.toNat + off by omega) ▸ lanes.2.2
  · simp [room] at clear

-- Both loops either stop or skip an entire delimiter-free interval.
private theorem skip_bounds (s : Array UInt8) (k w : Nat) (fits : s.size < 2^32)
    (hw : 0 < w) (stop : k = s.size ∨ s.getD k 0 = 10)
    (run : UInt32 → Nat → Option UInt32)
    (step : ∀ i f, run i (f+1) = some i ∨
      (run i (f+1) = run (i+w.toUInt32) f ∧ i.toNat+w ≤ s.size ∧
        ∀ off < w, s.getD (i.toNat+off) 0 ≠ 10))
    (i : UInt32) (hi : i.toNat ≤ k) (fuel : Nat) (budget : k-i.toNat < fuel) :
    ∃ j, run i fuel = some j ∧ i.toNat ≤ j.toNat ∧ j.toNat ≤ k := by
  induction fuel generalizing i with
  | zero => omega
  | succ f ih =>
    rcases step i f with done | ⟨next, room, clear⟩
    · exact ⟨i, done, by omega, hi⟩
    · have before : i.toNat + w ≤ k := by
        rcases stop with he | hit
        · omega
        · by_cases enough : i.toNat + w ≤ k
          · exact enough
          have missed := clear (k-i.toNat) (by omega)
          rw [Nat.add_sub_of_le hi] at missed
          exact (missed hit).elim
      have advance : (i+w.toUInt32).toNat = i.toNat+w := by
        rw [UInt32.toNat_add, u32_nat w (by omega), Nat.mod_eq_of_lt (by omega)]
      obtain ⟨j, run', lo, high⟩ := ih (i+w.toUInt32) (by omega) (by omega)
      exact ⟨j, next.trans run', by omega, high⟩

private theorem word_bounds (s : Array UInt8) (k : Nat) (fits : s.size < 2^32)
    (stop : k = s.size ∨ s.getD k 0 = 10) (i limit : UInt32) (hi : i.toNat ≤ k)
    (fuel : Nat) (budget : k-i.toNat < fuel) :
    ∃ j, skip_words s i limit fuel = some j ∧ i.toNat ≤ j.toNat ∧ j.toNat ≤ k := by
  apply skip_bounds s k 8 fits (by decide) stop (skip_words.loop1 s limit) _ i hi fuel budget
  intro pos f
  by_cases active : pos < limit
  · by_cases room : 8 ≤ s.size.toUInt32 ∧ pos ≤ s.size.toUInt32 - 8
    · have bound := room_nat s.size 8 pos fits (by decide) room.1 room.2
      have test : clear_word s pos f = some (!anyLF s pos) := by
        simp only [clear_word, room.1, room.2, decide_true, Bool.true_and, if_true, word_lf]
        rfl
      cases h : anyLF s pos with
      | true => left; simp [skip_words.loop1, active, test, h]
      | false =>
        right
        exact ⟨by simp [skip_words.loop1, active, test, h], bound,
          fun off hoff => clear_lane s pos off hoff (by omega) h⟩
    · left; simp [skip_words.loop1, active, clear_word, room]
  · left; simp [skip_words.loop1, active]

private theorem block_bounds (s : Array UInt8) (k : Nat) (fits : s.size < 2^32)
    (stop : k = s.size ∨ s.getD k 0 = 10) (i : UInt32) (hi : i.toNat ≤ k)
    (fuel : Nat) (budget : k-i.toNat < fuel) :
    ∃ j, skip_blocks s i fuel = some j ∧ i.toNat ≤ j.toNat ∧ j.toNat ≤ k := by
  apply skip_bounds s k 64 fits (by decide) stop (skip_blocks.loop1 s) _ i hi fuel budget
  intro pos f
  cases test : clear_block s pos f with
  | none =>
    unfold clear_block at test
    split at test <;> simp_all
  | some yes =>
    cases yes with
    | false => left; simp [skip_blocks.loop1, test]
    | true => exact Or.inr ⟨by simp [skip_blocks.loop1, test], clear_block_lanes s pos f fits test⟩

/-- All complete words before the scalar search are LF-free. The optimized
public operation returns the same token at every valid resume position. -/
theorem resume_at (s : Array UInt8) (start k fuel : Nat) (eof : Bool)
    (fits : s.size < 2^32) (hs : start ≤ k) (hk : k ≤ s.size)
    (pre : ∀ i, start ≤ i → i < k → s.getD i 0 ≠ 10)
    (stop : k = s.size ∨ s.getD k 0 = 10) (budget : k-start < fuel) :
    resume_line s ⟨start.toUInt32⟩ eof fuel = some
      (if k < s.size then tokenAt s k (k+1)
       else if !eof then .NeedMore ⟨s.size.toUInt32⟩
       else if k = 0 then .End else tokenAt s k k) := by
  have st := u32_nat start (by omega)
  have sn := u32_nat s.size fits
  have range : start.toUInt32 ≤ s.size.toUInt32 := by change start.toUInt32.toNat ≤ s.size.toUInt32.toNat; omega
  let limit := if s.size.toUInt32 - start.toUInt32 ≥ 32 then start.toUInt32 + 32 else s.size.toUInt32
  obtain ⟨first, probe, lo, hi⟩ := word_bounds s k fits stop start.toUInt32 limit (by omega) fuel (by omega)
  have finish (j : UInt32) (lo : start ≤ j.toNat) (hi : j.toNat ≤ k) :=
    finish_at s j.toNat k fuel eof fits hi hk (fun i hj h => pre i (by omega) h) stop (by omega)
  simp only [resume_line, range, decide_true, if_true, decide_eq_true_eq]
  rw [show (if s.size.toUInt32 - start.toUInt32 ≥ 32 then start.toUInt32 + 32 else s.size.toUInt32) = limit from rfl]
  rw [probe]
  by_cases wide : first = limit ∧ limit < s.size.toUInt32
  · rw [wide.1] at lo hi
    obtain ⟨b, blocks, bl, bh⟩ := block_bounds s k fits stop limit hi fuel (by omega)
    obtain ⟨j, words, jl, jh⟩ := word_bounds s k fits stop b s.size.toUInt32 bh fuel (by omega)
    simpa [wide.1, wide.2, blocks, words] using finish j (by omega) jh
  · simpa [wide] using finish first (by omega) hi

/-- A split read after any retained LF-free prefix agrees with a fresh scan. -/
theorem resume_eq_split (s : Array UInt8) (start k fuel : Nat) (eof : Bool)
    (fits : s.size < 2^32) (hs : start ≤ k) (hk : k ≤ s.size)
    (pre : ∀ i < k, s.getD i 0 ≠ 10) (stop : k = s.size ∨ s.getD k 0 = 10)
    (budget : k < fuel) :
    resume_line s ⟨start.toUInt32⟩ eof fuel = split_line s eof fuel := by
  have fresh := resume_at s 0 k fuel eof fits (by omega) hk (fun i _ h => pre i h) stop (by omega)
  have resumed := resume_at s start k fuel eof fits hs hk (fun i _ h => pre i h) stop (by omega)
  simp only [split_line, show (0 : Nat).toUInt32 = 0 by rfl] at *
  rw [fresh]
  exact resumed

/-- A source overcount reports failure without committing any prefix. -/
theorem read_overcount (s : ReaderState) (capacity : UInt32) (t : Transfer) (fuel : Nat)
    (over : t.count > capacity - s.end_) :
    after_read s capacity t fuel = some { s with last := ⟨0, .Failed, 0⟩ } := by
  simp [after_read, failed, over]

/-- An accepted refill preserves the pending cursor, commits exactly its
prefix without wrapping, and records a zero-progress ready read as stalled. -/
theorem read_accepted (s : ReaderState) (capacity : UInt32) (t : Transfer) (fuel : Nat)
    (valid : s.end_ ≤ capacity) (fits : t.count ≤ capacity - s.end_) :
    after_read s capacity t fuel = some { s with
      end_ := s.end_ + t.count
      last := if t.count = 0 ∧ t.status = .Ready then ⟨0, .Stalled, 0⟩ else t } ∧
    (s.end_ + t.count).toNat = s.end_.toNat + t.count.toNat ∧ s.end_ + t.count ≤ capacity := by
  constructor
  · have within : ¬t.count > capacity - s.end_ := UInt32.not_lt.mpr fits
    simp only [after_read, within, decide_false, Bool.false_eq_true, if_false]
    cases t with
    | mk n status cause =>
      cases status <;> by_cases h : n = 0 <;> simp_all [is_ready, stalled]
  · change t.count.toNat ≤ (capacity - s.end_).toNat at fits
    rw [UInt32.toNat_sub_of_le _ _ valid] at fits
    change s.end_.toNat ≤ capacity.toNat at valid
    have bound := capacity.toNat_lt
    have exactAdd : (s.end_ + t.count).toNat = s.end_.toNat + t.count.toNat := by
      rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]
    exact ⟨exactAdd, by change (s.end_ + t.count).toNat ≤ capacity.toNat; omega⟩

/-- Relocating the unread bytes preserves their length, search cursor, its
delimiter and the pending stream outcome. -/
theorem relocate_unread (s : ReaderState) (fuel : Nat) (valid : s.start ≤ s.end_) :
    relocated s fuel = some ⟨0, (s.end_.toNat - s.start.toNat).toUInt32, s.cursor, s.last, s.sought⟩ := by
  have sub := UInt32.toNat_sub_of_le _ _ valid
  simp [relocated, ← sub]

/-- Consuming a valid line advances over exactly its encoded bytes and resets
the search cursor for the next line, preserving the source outcome. -/
theorem consume_line (s : ReaderState) (item : Line) (fuel : Nat)
    (valid : s.start ≤ s.end_) (fits : item.advance ≤ s.end_ - s.start) :
    let next := s.start + item.advance
    after_line s item fuel =
      some (if next = s.end_ then ⟨0, 0, ⟨0⟩, s.last, s.sought⟩
        else ⟨next, s.end_, ⟨0⟩, s.last, s.sought⟩) ∧
      next.toNat = s.start.toNat + item.advance.toNat := by
  dsimp only
  constructor
  · by_cases h : s.start + item.advance = s.end_ <;> simp [after_line, h]
  · change item.advance.toNat ≤ (s.end_ - s.start).toNat at fits
    rw [UInt32.toNat_sub_of_le _ _ valid] at fits
    change s.start.toNat ≤ s.end_.toNat at valid
    have bound := s.end_.toNat_lt
    rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]

/-- A search resumes at its cursor only for the delimiter that produced it.
Any other delimiter starts again at the first unread byte. -/
theorem seek_cursor (s : ReaderState) (delim : UInt8) (fuel : Nat) :
    seeking s delim fuel = some
      (if s.sought = delim then s else { s with cursor := ⟨0⟩, sought := delim }) := by
  by_cases h : s.sought = delim <;> simp [seeking, h]

/-- Every sink outcome keeps its progress and cause, with the two exceptions
of an overcount and an unexplained zero on a nonempty request. -/
theorem checked_write_eq (offered : UInt32) (t : Transfer) (fuel : Nat) :
    checked_write offered t fuel = some (
      if t.count > offered then ⟨0, .Failed, 0⟩
      else if 0 < offered ∧ t.count = 0 ∧ t.status = .Ready then ⟨0, .Stalled, 0⟩
      else t) := by
  by_cases over : t.count > offered
  · simp [checked_write, over, failed]
  · cases hs : t.status <;> by_cases h : t.count = 0 <;>
      by_cases pos : 0 < offered <;> simp [checked_write, over, hs, h, pos, is_ready, stalled]

/-- A valid acknowledgement removes exactly the accepted prefix. The empty
queue is normalized to [0,0) and no offset addition wraps. -/
theorem drain_conserves (q : Range) (n : UInt32) (fuel : Nat)
    (valid : q.start ≤ q.end_) (fits : n ≤ q.end_ - q.start) :
    ∃ r, after_drain q n fuel = some r ∧ r.start ≤ r.end_ ∧
      r.end_.toNat - r.start.toNat + n.toNat = q.end_.toNat - q.start.toNat ∧
      (if n = q.end_ - q.start then r = ⟨0, 0⟩
       else r.start.toNat = q.start.toNat + n.toNat ∧ r.end_ = q.end_) := by
  have sub := UInt32.toNat_sub_of_le _ _ valid
  change n.toNat ≤ (q.end_ - q.start).toNat at fits
  change q.start.toNat ≤ q.end_.toNat at valid
  have bound := q.end_.toNat_lt
  have add : (q.start + n).toNat = q.start.toNat + n.toNat := by
    rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]
  by_cases full : n = q.end_ - q.start
  · exact ⟨⟨0, 0⟩, by simp [after_drain, full], by decide, by simp [full, sub], by simp [full]⟩
  · exact ⟨⟨q.start + n, q.end_⟩, by simp [after_drain, full],
      by change (q.start + n).toNat ≤ q.end_.toNat; omega,
      by change q.end_.toNat - (q.start + n).toNat + n.toNat = _; omega,
      by simp [full, add]⟩

-- Transfer the bytes package's copy theorem across the two extracted namespaces.
private theorem copy_success (dst src out : Array UInt8) (fuel : Nat)
    (small : dst.size < 2^32) (fits : src.size ≤ dst.size)
    (copied : Bytes.copy_into dst src fuel = some (.Ok src.size.toUInt32, out)) :
    copy_into dst src fuel = some (.Ok src.size.toUInt32, out) := by
  have room : ¬dst.size.toUInt32 < src.size.toUInt32 := by
    rw [UInt32.lt_iff_toNat_lt, u32_nat _ small, u32_nat _ (by omega)]
    omega
  have loops (d : Array UInt8) (i : UInt32) (f : Nat) :
      copy_into.loop1 d src src.size.toUInt32 i f =
        Bytes.copy_into.loop1 d src src.size.toUInt32 i f := by
    induction f generalizing d i with
    | zero => rfl
    | succ f ih => simp only [copy_into.loop1, Bytes.copy_into.loop1]; split <;> simp [ih]
  cases h : Bytes.copy_into.loop1 dst src src.size.toUInt32 0 fuel with
  | none => simp [Bytes.copy_into, room, h] at copied
  | some v => obtain ⟨d, i⟩ := v; simpa [copy_into, loops, Bytes.copy_into, room, h] using copied

/-- Staging copies as many bytes as fit after the offset, preserves the
prefix and every unused tail byte, and returns the exact input count. -/
theorem stage_prefix (data src : Array UInt8) (at_ : UInt32) (fuel : Nat)
    (small : data.size < 2^32) (sourceSmall : src.size < 2^32)
    (valid : at_.toNat ≤ data.size) (budget : min src.size (data.size - at_.toNat) < fuel) :
    let tail := data.extract at_.toNat data.size
    let n := min src.size tail.size
    ∃ dst, stage_bytes data at_ src fuel = some (n.toUInt32, data.extract 0 at_.toNat ++ dst) ∧
      dst.size = tail.size ∧ ∀ i, dst.getD i 0 = if i < n then src.getD i 0 else tail.getD i 0 := by
  let tail := data.extract at_.toNat data.size
  let n := min src.size tail.size
  have ts : tail.size = data.size - at_.toNat := by simp [tail]
  have nn := u32_nat n (by dsimp [n]; omega)
  have ns : n ≤ src.size := Nat.min_le_left _ _
  have nd : n ≤ tail.size := Nat.min_le_right _ _
  let chunk := src.extract 0 n
  have ps : chunk.size = n := by simp [chunk, Nat.min_eq_left ns]
  obtain ⟨dst, copied, size, get⟩ := Bytes.copy_into_spec tail chunk fuel
    (by omega) (by omega) (by dsimp [n] at *; omega)
  have cp := copy_success tail chunk dst fuel (by omega) (by omega) copied
  have count : (if src.size.toUInt32 < tail.size.toUInt32 then src.size.toUInt32
      else tail.size.toUInt32) = n.toUInt32 := by
    simp only [UInt32.lt_iff_toNat_lt, u32_nat _ sourceSmall, u32_nat _ (by omega : tail.size < 2^32)]
    split <;> rename_i h
    · simp [n, Nat.min_eq_left (by omega : src.size ≤ tail.size)]
    · simp [n, Nat.min_eq_right (by omega : tail.size ≤ src.size)]
  refine ⟨dst, ?_, size, ?_⟩
  · have last : at_.toNat + dst.size = data.size := by omega
    unfold stage_bytes
    simp only [u32_nat _ small, decide_eq_true_eq, show data.extract at_.toNat data.size = tail from rfl,
      count, nn, UInt32.reduceToNat]
    change (do let (_, result) ← copy_into tail chunk fuel
               pure (n.toUInt32, data.extract 0 at_.toNat ++ result ++ data.extract (at_.toNat + result.size) data.size)) = _
    simp [cp, last, n]
  · intro i
    change dst.getD i 0 = if i < n then src.getD i 0 else tail.getD i 0
    rw [get, ps]
    by_cases hi : i < n
    · simp only [hi, if_true]
      have inside : i < src.size := by omega
      simp [chunk, Array.getD_eq_getD_getElem?, Nat.min_eq_left ns, hi, inside]
    · simp [hi]

end Oak.Stdlib.Bufio
