import Oak.SATPropagationExtracted
import Oak.SolverLaws

/-! The bounded learned-record copy in the extracted SAT solver. Source, record
and state addresses are ordinary word offsets. All state and untouched record
words retain their initial values unless specified by the append. -/

namespace Oak.SATPropagation.RecordCopy

abbrev usedAt (l : SatLayout) := l.state_at.toNat + 26
abbrev onAt (l : SatLayout) := l.state_at.toNat + 27
abbrev overflowAt (l : SatLayout) := l.state_at.toNat + 30
abbrev used (l : SatLayout) (m : Array UInt32) := m.getD (usedAt l) 0
abbrev room (l : SatLayout) (m : Array UInt32) := l.record_cap.toNat - (used l m).toNat
abbrev dest (l : SatLayout) (m : Array UInt32) := l.record_at.toNat + (used l m).toNat

/-- The source (learned literals or hints) precedes the record. The record
precedes the three state words. Each actually used address fits UInt32. -/
structure Ready (l : SatLayout) (m : Array UInt32) (source count : UInt32) : Prop where
  sourceBefore : source.toNat + count.toNat ≤ l.record_at.toNat
  recordBefore : l.record_at.toNat + l.record_cap.toNat ≤ l.state_at.toNat
  stateFits : overflowAt l < m.size
  noWrap : overflowAt l < 2 ^ 32
  cursor : (used l m).toNat ≤ l.record_cap.toNat

/-- Words in an appended interval come from the original source. -/
def prefixWord (m : Array UInt32) (source dest n q : Nat) : UInt32 :=
  if dest ≤ q ∧ q < dest + n then m.getD (source + (q - dest)) 0 else m.getD q 0

/-- The complete observable contents after processing n requested words. Flags
retain their original values until an attempted append exceeds capacity. -/
def wordAt (l : SatLayout) (m : Array UInt32) (source : UInt32) (n q : Nat) : UInt32 :=
  let take := min n (room l m)
  if q = usedAt l then UInt32.ofNat ((used l m).toNat + take)
  else if room l m < n ∧ q = onAt l then 0
  else if room l m < n ∧ q = overflowAt l then 1
  else prefixWord m source.toNat (dest l m) take q

structure Appended (l : SatLayout) (before after : Array UInt32) (source : UInt32) (n : Nat) : Prop where
  size : after.size = before.size
  read : ∀ q, after.getD q 0 = wordAt l before source n q

private theorem addAddr (a b : UInt32) (h : a.toNat + b.toNat < 2 ^ 32) :
    (a + b).toNat = a.toNat + b.toNat := by rw [UInt32.toNat_add, Nat.mod_eq_of_lt h]

private theorem readWrite (m : Array UInt32) (i q : Nat) (word : UInt32) (room : i < m.size) :
    (m.setIfInBounds i word).getD q 0 = if q = i then word else m.getD q 0 := by
  by_cases same : q = i
  · subst q; simp [room, Array.getD_eq_getD_getElem?]
  · simp [same, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_ne (Ne.symm same)]

private theorem stateAddrs {l : SatLayout} {m : Array UInt32} {s c : UInt32} (r : Ready l m s c) :
    (l.state_at + ST_RECORD_USED).toNat = usedAt l ∧ (l.state_at + ST_RECORD_ON).toNat = onAt l ∧
      (l.state_at + ST_RECORD_OVERFLOW).toNat = overflowAt l := by
  have h := r.noWrap
  change l.state_at.toNat + 30 < 2^32 at h
  exact ⟨addAddr _ _ (by change l.state_at.toNat + 26 < 2^32; omega),
    addAddr _ _ (by change l.state_at.toNat + 27 < 2^32; omega), addAddr _ _ h⟩

/-- Snapshot copy in ascending slot order. -/
private def copy (m : Array UInt32) (source dest : Nat) : Nat → Array UInt32
  | 0 => m
  | n + 1 => (copy m source dest n).setIfInBounds (dest + n) (m.getD (source + n) 0)

private theorem copy_size (m : Array UInt32) (s d n : Nat) : (copy m s d n).size = m.size := by
  induction n with
  | zero => rfl
  | succ n ih => simp [copy, ih]

private theorem copy_read (m : Array UInt32) (s d n q : Nat) (fits : d + n ≤ m.size) :
    (copy m s d n).getD q 0 = prefixWord m s d n q := by
  induction n with
  | zero => simp only [copy, prefixWord, Nat.add_zero, if_neg (show ¬ (d ≤ q ∧ q < d) by omega)]
  | succ n ih =>
    rw [copy, readWrite _ _ _ _ (by rw [copy_size]; omega), ih (by omega)]
    unfold prefixWord
    by_cases last : q = d + n
    · subst q; simp
    · simp only [if_neg last, show (d ≤ q ∧ q < d + (n+1)) ↔ d ≤ q ∧ q < d+n by omega]

private def roomWord (l : SatLayout) (m : Array UInt32) : UInt32 :=
  if used l m < l.record_cap then l.record_cap - used l m else 0

private def takeWord (l : SatLayout) (m : Array UInt32) (count : UInt32) : UInt32 :=
  if count < roomWord l m then count else roomWord l m

private theorem takeNat (l : SatLayout) (m : Array UInt32) (count : UInt32) :
    (takeWord l m count).toNat = min count.toNat (room l m) := by
  have rem : (roomWord l m).toNat = room l m := by
    unfold roomWord
    split
    next h => exact UInt32.toNat_sub_of_le _ _ (UInt32.le_of_lt h)
    next h => exact (Nat.sub_eq_zero_of_le (UInt32.le_iff_toNat_le.mp (UInt32.not_lt.mp h))).symm
  unfold takeWord
  split
  next h => have := UInt32.lt_iff_toNat_lt.mp h; rw [← rem]; omega
  next h => have := UInt32.le_iff_toNat_le.mp (UInt32.not_lt.mp h); rw [← rem]; omega

/-- Loop invariant: the first j words are the original source prefix; the
current source word is untouched by those earlier writes. -/
private theorem loop {l : SatLayout} {m : Array UInt32} {s count : UInt32} (r : Ready l m s count)
    (j : UInt32) (fuel : Nat) (inside : j.toNat ≤ (takeWord l m count).toNat)
    (enough : (takeWord l m count).toNat - j.toNat < fuel) :
    sat_record_words.loop1 l (copy m s.toNat (dest l m) j.toNat) s (used l m) (takeWord l m count) j fuel =
      some (copy m s.toNat (dest l m) (takeWord l m count).toNat, takeWord l m count) := by
  induction fuel generalizing j with
  | zero => omega
  | succ fuel ih =>
    by_cases more : j < takeWord l m count
    · have hj := UInt32.lt_iff_toNat_lt.mp more
      have limit := takeNat l m count
      have src := r.sourceBefore
      have range := r.recordBefore
      have fits := r.stateFits
      have valid := r.cursor
      have top := r.noWrap
      change l.state_at.toNat + 30 < m.size at fits
      change l.state_at.toNat + 30 < 2^32 at top
      change (takeWord l m count).toNat = min _ (l.record_cap.toNat - (used l m).toNat) at limit
      have dst := addAddr l.record_at (used l m) (by omega)
      have dstj := addAddr (l.record_at + used l m) j (by rw [dst]; omega)
      have srcj := addAddr s j (by omega)
      have plus : (j + 1).toNat = j.toNat + 1 := addAddr j 1 (by change j.toNat + 1 < 2^32; omega)
      have initial : (copy m s.toNat (dest l m) j.toNat).getD (s.toNat + j.toNat) 0 = m.getD (s.toNat + j.toNat) 0 := by
        rw [copy_read _ _ _ _ _ (by unfold dest; omega), prefixWord, if_neg (by unfold dest; omega)]
      have tail := ih (j+1) (by rw [plus]; omega) (by rw [plus]; omega)
      rw [plus, copy] at tail
      simpa only [sat_record_words.loop1, more, decide_true, if_true, dstj, dst, srcj, initial] using tail
    · have eq : j = takeWord l m count := UInt32.toNat_inj.mp (by have := UInt32.le_iff_toNat_le.mp (UInt32.not_lt.mp more); omega)
      subst j; simp [sat_record_words.loop1]

private def publish (l : SatLayout) (a : Array UInt32) (cursor : UInt32) (short : Prop) [Decidable short] :=
  let a := a.setIfInBounds (usedAt l) cursor
  if short then (a.setIfInBounds (onAt l) 0).setIfInBounds (overflowAt l) 1 else a

theorem bulk {l : SatLayout} {m : Array UInt32} {source count : UInt32} (r : Ready l m source count)
    (fuel : Nat) (enough : min count.toNat (room l m) < fuel) :
    ∃ out, sat_record_words l m source count fuel = some ((), out) ∧ Appended l m out source count.toNat := by
  let n := min count.toNat (room l m)
  let a := copy m source.toNat (dest l m) n
  let cursor := UInt32.ofNat ((used l m).toNat + n)
  let out := publish l a cursor (room l m < count.toNat)
  have take := takeNat l m count
  have valid := r.cursor
  have bound := r.recordBefore
  have fits := r.stateFits
  have top := r.noWrap
  change l.state_at.toNat + 30 < m.size at fits
  change l.state_at.toNat + 30 < 2^32 at top
  have end_ : (used l m).toNat + n ≤ l.record_cap.toNat := by dsimp [n, room]; omega
  have encoded : used l m + takeWord l m count = cursor := by
    apply UInt32.toNat_inj.mp
    rw [addAddr _ _ (by rw [take]; change (used l m).toNat + n < 2^32; omega), take]
    exact (Nat.mod_eq_of_lt (show (used l m).toNat + n < 2^32 by omega)).symm
  have short : takeWord l m count < count ↔ room l m < count.toNat := by
    rw [UInt32.lt_iff_toNat_lt, take]; omega
  obtain ⟨usedAddr, onAddr, overflowAddr⟩ := stateAddrs r
  have scan : sat_record_words.loop1 l m source (used l m) (takeWord l m count) 0 fuel = some (a, takeWord l m count) := by
    simpa only [UInt32.toNat_zero, copy, take, a, n] using loop r 0 fuel (by simp only [UInt32.toNat_zero]; omega)
      (by simp only [UInt32.toNat_zero, Nat.sub_zero, take]; exact enough)
  refine ⟨out, ?_, ?_⟩
  · simp only [sat_record_words, sat_state, sat_set, Option.pure_def, bind, Option.bind_some,
      usedAddr, onAddr, overflowAddr, decide_eq_true_eq]
    change (sat_record_words.loop1 l m source (used l m) (takeWord l m count) 0 fuel).bind _ = _
    rw [scan]
    let b := a.setIfInBounds (usedAt l) (used l m + takeWord l m count)
    change (if takeWord l m count < count then some ((b.setIfInBounds (onAt l) 0).setIfInBounds (overflowAt l) 1)
      else some b).bind (fun result => some ((), result)) = some ((), out)
    by_cases test : takeWord l m count < count
    · simp only [if_pos test, Option.bind_some, out, publish, if_pos (short.mp test), b, encoded]
    · simp only [if_neg test, Option.bind_some, out, publish, if_neg (test ∘ short.mpr), b, encoded]
  · have sz : a.size = m.size := copy_size _ _ _ _
    have rd (q : Nat) : a.getD q 0 = prefixWord m source.toNat (dest l m) n q :=
      copy_read _ _ _ _ _ (by unfold dest; omega)
    constructor
    · unfold out publish; split <;> simp [sz]
    · intro q
      unfold out publish wordAt
      by_cases shortfall : room l m < count.toNat
      · simp only [shortfall, if_true, true_and]
        rw [readWrite _ _ _ _ (by simp only [Array.size_setIfInBounds, sz]; exact fits),
          readWrite _ _ _ _ (by simp only [Array.size_setIfInBounds, sz]; unfold onAt; omega),
          readWrite _ _ _ _ (by rw [sz]; unfold usedAt; omega), rd]
        by_cases c : q = usedAt l <;> by_cases o : q = onAt l <;> by_cases v : q = overflowAt l <;>
          first | (exfalso; unfold usedAt onAt overflowAt at *; omega) | simp [c, o, v, cursor, n]
      · simp only [shortfall, false_and, if_false]
        rw [readWrite _ _ _ _ (by rw [sz]; unfold usedAt; omega), rd]

/-- The old increasing-index loop: every iteration reads the current source
word and calls the extracted scalar writer, including after capacity is reached. -/
def scalarFold (l : SatLayout) (m : Array UInt32) (s : UInt32) (fuel : Nat) : Nat → Option (Unit × Array UInt32)
  | 0 => some ((), m)
  | n + 1 => do
    let (_, a) ← scalarFold l m s fuel n
    sat_record_word l a (a.getD (s + UInt32.ofNat n).toNat 0) fuel

private theorem succFits (l : SatLayout) (m : Array UInt32) (s : UInt32) (n q : Nat) (fits : n < room l m) :
    wordAt l m s (n+1) q = if q = usedAt l then UInt32.ofNat ((used l m).toNat+n+1)
      else if q = dest l m+n then m.getD (s.toNat+n) 0 else wordAt l m s n q := by
  simp only [wordAt, Nat.min_eq_left (show n+1 ≤ room l m by omega), Nat.min_eq_left (Nat.le_of_lt fits),
    show ¬ room l m < n+1 by omega, show ¬ room l m < n by omega, false_and, if_false]
  by_cases cursor : q = usedAt l
  · simp [cursor, Nat.add_assoc]
  · simp only [if_neg cursor, prefixWord]
    by_cases last : q = dest l m + n
    · subst q; simp
    · simp only [if_neg last, show (dest l m ≤ q ∧ q < dest l m + (n+1)) ↔ dest l m ≤ q ∧ q < dest l m + n by omega]

private theorem succFull (l : SatLayout) (m : Array UInt32) (s : UInt32) (n q : Nat) (full : room l m ≤ n) :
    wordAt l m s (n+1) q = if q = overflowAt l then 1 else if q = onAt l then 0 else wordAt l m s n q := by
  simp only [wordAt, Nat.min_eq_right full, Nat.min_eq_right (show room l m ≤ n+1 by omega),
    show room l m < n+1 by omega, true_and]
  by_cases c : q = usedAt l <;> by_cases o : q = onAt l <;> by_cases v : q = overflowAt l <;>
    first | (exfalso; unfold usedAt onAt overflowAt at *; omega) | simp [c, o, v]

private theorem scalar {l : SatLayout} {m : Array UInt32} {s count : UInt32} (r : Ready l m s count)
    (fuel n : Nat) (within : n ≤ count.toNat) :
    ∃ out, scalarFold l m s fuel n = some ((), out) ∧ Appended l m out s n := by
  have src := r.sourceBefore
  have before := r.recordBefore
  have sz := r.stateFits
  have top := r.noWrap
  have init := r.cursor
  change l.state_at.toNat + 30 < m.size at sz
  change l.state_at.toNat + 30 < 2^32 at top
  obtain ⟨usedAddr, onAddr, overflowAddr⟩ := stateAddrs r
  induction n with
  | zero =>
    refine ⟨m, rfl, rfl, ?_⟩
    intro q
    simp only [wordAt, Nat.zero_min, Nat.add_zero, UInt32.ofNat_toNat, Nat.not_lt_zero, false_and, if_false,
      prefixWord, if_neg (show ¬(dest l m ≤ q ∧ q < dest l m) by omega)]
    by_cases cur : q = usedAt l <;> simp [cur]
  | succ n ih =>
    obtain ⟨a, run, step⟩ := ih (by omega)
    have current : used l a = UInt32.ofNat ((used l m).toNat + min n (room l m)) := by
      simpa only [wordAt, if_pos rfl, if_true] using step.read (usedAt l)
    have usedNat : (used l a).toNat = (used l m).toNat + min n (room l m) := by
      rw [current]; apply Nat.mod_eq_of_lt
      unfold room; omega
    have nx : (UInt32.ofNat n).toNat = n := Nat.mod_eq_of_lt (by have := count.toNat_lt; omega)
    have sourceAddr := addAddr s (UInt32.ofNat n) (by rw [nx]; omega)
    have sourceRead : a.getD (s + UInt32.ofNat n).toNat 0 = m.getD (s.toNat+n) 0 := by
      rw [sourceAddr, nx, step.read]
      simp (disch := omega) only [wordAt, prefixWord, usedAt, onAt, overflowAt, dest, if_neg]
    rw [scalarFold, run]
    by_cases fits : n < room l m
    · have scalarFits : used l a < l.record_cap := UInt32.lt_iff_toNat_lt.mpr (by
        rw [usedNat, Nat.min_eq_left (Nat.le_of_lt fits)]; unfold room at fits; omega)
      have dx : (l.record_at + used l a).toNat = dest l m + n := by
        rw [addAddr _ _ (by have := UInt32.lt_iff_toNat_lt.mp scalarFits; omega), usedNat, Nat.min_eq_left (Nat.le_of_lt fits)]
        unfold dest; omega
      have inc : used l a + 1 = UInt32.ofNat ((used l m).toNat+n+1) := by
        apply UInt32.toNat_inj.mp
        have h : (used l m).toNat + n+1 < 2^32 := by unfold room at fits; omega
        rw [addAddr _ _ (by change (used l a).toNat+1 < 2^32; rw [usedNat, Nat.min_eq_left (Nat.le_of_lt fits)]; exact h),
          usedNat, Nat.min_eq_left (Nat.le_of_lt fits)]
        exact (Nat.mod_eq_of_lt h).symm
      let b := (a.setIfInBounds (dest l m+n) (m.getD (s.toNat+n) 0)).setIfInBounds (usedAt l) (used l a + 1)
      refine ⟨b, ?_, by simp [b, step.size], ?_⟩
      · simp only [sat_record_word, sat_state, sat_set, Option.pure_def, bind, Option.bind_some, usedAddr, decide_eq_true_eq]
        change Option.bind (if used l a < l.record_cap then _ else _) _ = _
        rw [if_pos scalarFits]; simp only [Option.bind_some, dx, b, sourceRead]
      · intro q
        simp only [b, readWrite _ _ _ _ (show usedAt l < (a.setIfInBounds (dest l m+n) (m.getD (s.toNat+n) 0)).size by
          simp only [Array.size_setIfInBounds, step.size]; unfold usedAt; omega)]
        rw [readWrite _ _ _ _ (by rw [step.size]; unfold room at fits; unfold dest; omega),
          step.read, succFits _ _ _ _ _ fits, inc]
    · have full : room l m ≤ n := by omega
      have scalarFull : ¬used l a < l.record_cap := by
        rw [UInt32.lt_iff_toNat_lt, usedNat, Nat.min_eq_right full]; unfold room; omega
      let b := (a.setIfInBounds (onAt l) 0).setIfInBounds (overflowAt l) 1
      refine ⟨b, ?_, by simp [b, step.size], ?_⟩
      · simp only [sat_record_word, sat_state, sat_set, Option.pure_def, bind, Option.bind_some,
          usedAddr, onAddr, overflowAddr, decide_eq_true_eq]
        change Option.bind (if used l a < l.record_cap then _ else _) _ = _
        rw [if_neg scalarFull]; rfl
      · intro q
        rw [succFull _ _ _ _ _ full]
        unfold b
        rw [readWrite _ _ _ _ (by simp only [Array.size_setIfInBounds, step.size]; exact r.stateFits),
          readWrite _ _ _ _ (by rw [step.size]; unfold onAt; omega), step.read]

/-- The production bounded writer returns the same entire arena as calling
the production scalar writer once per source word in the old loop. -/
theorem bulk_eq_scalar {l : SatLayout} {m : Array UInt32} {source count : UInt32} (r : Ready l m source count)
    (fuel : Nat) (enough : min count.toNat (room l m) < fuel) :
    sat_record_words l m source count fuel = scalarFold l m source fuel count.toNat := by
  obtain ⟨a, bulkRun, effect⟩ := bulk r fuel enough
  obtain ⟨b, scalarRun, scalarEffect⟩ := scalar r fuel count.toNat (Nat.le_refl _)
  have same : a = b := by
    apply Array.ext (effect.size.trans scalarEffect.size.symm)
    intro i ha hb
    have eq := (effect.read i).trans (scalarEffect.read i).symm
    simpa [Array.getD_eq_getD_getElem?, ha, hb] using eq
  rw [bulkRun, scalarRun, same]

/-- The published cursor is a normal integer count. A short copy disables
recording and sets overflow; exact fit retains both incoming flag words. -/
theorem published {l : SatLayout} {m out : Array UInt32} {source count : UInt32} (r : Ready l m source count)
    (effect : Appended l m out source count.toNat) :
    (used l out).toNat = (used l m).toNat + min count.toNat (room l m) ∧
    out.getD (onAt l) 0 = (if room l m < count.toNat then 0 else m.getD (onAt l) 0) ∧
    out.getD (overflowAt l) 0 = (if room l m < count.toNat then 1 else m.getD (overflowAt l) 0) := by
  have cap := r.cursor
  have before := r.recordBefore
  have top := r.noWrap
  change l.state_at.toNat + 30 < 2^32 at top
  have end_ : (used l m).toNat + min count.toNat (room l m) ≤ l.record_cap.toNat := by unfold room; omega
  constructor
  · change (out.getD (usedAt l) 0).toNat = _
    rw [effect.read]
    simp only [wordAt, if_true]
    exact Nat.mod_eq_of_lt (by omega)
  · by_cases short : room l m < count.toNat <;>
      simp (disch := omega) only [effect.read, wordAt, short, onAt, overflowAt, usedAt,
        prefixWord, dest, true_and, false_and, if_true, if_false, if_neg]

/-- An ordinary list view of a contiguous region, used by the sequence law. -/
def words (m : Array UInt32) (start count : Nat) : List UInt32 :=
  (List.range count).map (fun i => m.getD (start + i) 0)

private theorem record_list {l : SatLayout} {m out : Array UInt32} {s c : UInt32} (r : Ready l m s c)
    (h : Appended l m out s c.toNat) :
    words out l.record_at.toNat (used l out).toNat =
      words m l.record_at.toNat (used l m).toNat ++ (words m s.toNat c.toNat).take (room l m) := by
  have end_ := (published r h).1
  have cap := r.cursor
  have before := r.recordBefore
  have extent : (used l m).toNat + min c.toNat (room l m) ≤ l.record_cap.toNat := by unfold room; omega
  rw [end_]
  simp only [words, List.range_add, List.map_append, List.map_map, ← List.map_take, List.take_range,
    Nat.min_comm (room l m) c.toNat]
  congr 1
  · apply List.map_congr_left
    intro i hi
    have earlier := List.mem_range.mp hi
    rw [h.read]
    simp (disch := omega) only [wordAt, prefixWord, dest, usedAt, onAt, overflowAt, if_neg]
  · apply List.map_congr_left
    intro i hi
    have inside := List.mem_range.mp hi
    simp only [Function.comp_apply, h.read]
    simp (disch := omega) only [wordAt, prefixWord, dest, usedAt, onAt, overflowAt, if_neg, if_pos]
    rw [show l.record_at.toNat + ((used l m).toNat + i) - (l.record_at.toNat + (used l m).toNat) = i by omega]

/-- The actual record contents and overflow bit implement the previously
proved list append law, including initial overflow and empty source intervals. -/
theorem refines_recordWords {l : SatLayout} {m out : Array UInt32} {source count : UInt32}
    (r : Ready l m source count) (fuel : Nat) (enough : min count.toNat (room l m) < fuel)
    (run : sat_record_words l m source count fuel = some ((), out)) :
    (words out l.record_at.toNat (used l out).toNat, out.getD (overflowAt l) 0 == 1) =
      Oak.SolverLaws.recordWords l.record_cap.toNat (words m l.record_at.toNat (used l m).toNat)
        (m.getD (overflowAt l) 0 == 1) (words m source.toNat count.toNat) := by
  obtain ⟨a, executed, h⟩ := bulk r fuel enough
  have eq : a = out := by simpa [run] using executed.symm
  subst out
  rw [Oak.SolverLaws.recordWords_prefix, record_list r h, (published r h).2.2]
  simp only [words, List.length_map, List.length_range, room]
  by_cases short : l.record_cap.toNat - (used l m).toNat < count.toNat <;> simp only [short, if_true, if_false, decide_true, decide_false, Bool.or_true, Bool.or_false, BEq.rfl]

end Oak.SATPropagation.RecordCopy
