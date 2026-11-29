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
  have loops (n i : UInt32) (f : Nat) : find.loop1 a 10 n i f = Bytes.find.loop1 a 10 n i f := by
    induction f generalizing i with
    | zero => rfl
    | succ f ih => simp only [find.loop1, Bytes.find.loop1]; split <;> simp [ih]
  have same : find.loop1 a 10 a.size.toUInt32 0 fuel =
      Bytes.find.loop1 a 10 a.size.toUInt32 0 fuel := loops _ _ _
  cases hr : Bytes.find.loop1 a 10 a.size.toUInt32 0 fuel with
  | none => simp [Bytes.find, hr] at h
  | some j =>
    by_cases hj : j = a.size.toUInt32 <;> by_cases he : k = a.size.toUInt32 <;>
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

private theorem word_step (s : Array UInt8) (i : UInt32) (f : Nat) :
    skip_words.loop1 s i (f+1) =
      (if 8 ≤ s.size.toUInt32 ∧ i ≤ s.size.toUInt32 - 8 ∧ anyLF s i = false
       then skip_words.loop1 s (i+8) f else some i) := by
  rw [skip_words.loop1]
  by_cases room : 8 ≤ s.size.toUInt32 ∧ i ≤ s.size.toUInt32 - 8
  · have hw : clear_word s i f = some (!anyLF s i) := by
      unfold clear_word
      simp only [room.1, room.2, decide_true, Bool.true_and, if_true, word_lf]
      rfl
    rw [hw]; cases h : anyLF s i <;> simp [room.1, room.2]
  · simp [clear_word, room, bind, Option.bind]
    intro h8 space _
    exact (room ⟨h8, space⟩).elim

private theorem clear_lane (s : Array UInt8) (i : UInt32) (off : Nat) (small : off < 8)
    (fits : i.toNat + 8 < 2^32) (clear : anyLF s i = false) : s.getD (i.toNat + off) 0 ≠ 10 := by
  simp only [anyLF, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at clear
  simp only [UInt32.toNat_add, UInt32.reduceToNat] at clear
  have nowrap (d : Nat) (h : d < 8) : (i.toNat+d) % (2^32) = i.toNat+d := Nat.mod_eq_of_lt (by omega)
  simp (disch := decide) only [nowrap] at clear
  have indexes : off = 0 ∨ off = 1 ∨ off = 2 ∨ off = 3 ∨ off = 4 ∨ off = 5 ∨ off = 6 ∨ off = 7 := by omega
  obtain ⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩ := clear
  rcases indexes with h|h|h|h|h|h|h|h <;> subst off <;> assumption

private theorem skip_loop_bounds (s : Array UInt8) (k : Nat) (fits : s.size < 2^32)
    (stop : k = s.size ∨ s.getD k 0 = 10)
    (i : UInt32) (hi : i.toNat ≤ k) (fuel : Nat) (budget : k-i.toNat < fuel) :
    ∃ j, skip_words.loop1 s i fuel = some j ∧ i.toNat ≤ j.toNat ∧ j.toNat ≤ k := by
  induction fuel generalizing i with
  | zero => omega
  | succ f ih =>
    rw [word_step]
    split
    · rename_i advance
      obtain ⟨h8, space, clear⟩ := advance
      have hw : i.toNat + 8 ≤ s.size := by
        change i.toNat ≤ (s.size.toUInt32 - 8).toNat at space
        rw [UInt32.toNat_sub_of_le _ _ h8, u32_nat _ fits] at space
        change i.toNat ≤ s.size - 8 at space
        change 8 ≤ s.size.toUInt32.toNat at h8
        rw [u32_nat _ fits] at h8
        omega
      have canSkip : i.toNat + 8 ≤ k := by
        rcases stop with h | hit
        · omega
        · by_cases h : k-i.toNat < 8
          · have missed := clear_lane s i (k-i.toNat) h (by omega) clear
            rw [Nat.add_sub_of_le hi] at missed
            exact (missed hit).elim
          · omega
      have step : (i+8).toNat = i.toNat+8 := by
        rw [UInt32.toNat_add, show (8 : UInt32).toNat = 8 by decide, Nat.mod_eq_of_lt (by omega)]
      obtain ⟨j, run, lo, high⟩ := ih (i+8) (by omega) (by omega)
      exact ⟨j, run, by omega, high⟩
    · exact ⟨i, rfl, by omega, hi⟩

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
  obtain ⟨j, run, lo, hi⟩ := skip_loop_bounds s k fits stop start.toUInt32 (by omega) fuel (by omega)
  have skipped : skip_words s start.toUInt32 fuel = some j := by simp [skip_words, run]
  have result := finish_at s j.toNat k fuel eof fits hi hk (fun i hj h => pre i (by omega) h) stop (by omega)
  simpa [resume_line, range, skipped] using result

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

end Oak.Stdlib.Bufio
