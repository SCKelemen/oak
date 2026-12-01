import Oak.Stdlib.StringsValidatedScalarLaws
import Oak.Stdlib.BytesLaws

namespace Oak.Stdlib.Strings

open Simd.Bytes16 (splat load eqMask andMask any)

def runePairAt (src : Array UInt8) (a b : UInt8) (gap i : UInt32) : Prop :=
  src.getD i.toNat 0 = a ∧ src.getD (i+gap).toNat 0 = b

-- Every skipped SIMD block ends at or before the first matching pair.
private theorem pair_blocks (src : Array UInt8) (a b : UInt8) (gap n k : UInt32)
    (bound : k ≤ n) (fits : n.toNat + gap.toNat < 2^32) (stop : k = n ∨ runePairAt src a b gap k)
    (i : UInt32) (fuel : Nat) (lo : i ≤ k) (enough : k.toNat - i.toNat < fuel) :
    ∃ p, text_find_short_rune.loop1 src gap n (splat a) (splat b) i fuel = some p ∧ p ≤ k := by
  induction fuel generalizing i with
  | zero => omega
  | succ fuel ih =>
    rw [text_find_short_rune.loop1]
    by_cases room : (16 : UInt32) ≤ n - i
    · simp only [room, decide_true, if_true, text_rune_block, pure_bind, Bool.not_eq_true']
      split
      · rename_i clear
        have ik := UInt32.le_iff_toNat_le.mp lo
        have kn := UInt32.le_iff_toNat_le.mp bound
        have space := UInt32.le_iff_toNat_le.mp room
        rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_trans lo bound)] at space
        change 16 ≤ n.toNat - i.toNat at space
        have plus (j : UInt32) (h : j.toNat ≤ n.toNat) :
            (j+gap).toNat = j.toNat + gap.toNat := by rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]
        have next : (i+16).toNat = i.toNat+16 := by
          rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by change i.toNat+16 < 2^32; omega)]; rfl
        have keep : i.toNat+16 ≤ k.toNat := by
          by_cases keep : i.toNat+16 ≤ k.toNat
          · exact keep
          exfalso
          rcases stop with rfl | ⟨headByte, tailByte⟩
          · omega
          · simp only [any, Vector.any_eq_false] at clear
            have lane := clear (k.toNat-i.toNat) (by omega)
            have headPos : i.toNat+(k.toNat-i.toNat) = k.toNat := by omega
            have tailPos : (i+gap).toNat+(k.toNat-i.toNat) = (k+gap).toNat := by
              rw [plus i (by omega), plus k kn]; omega
            simp only [andMask, eqMask, load, splat, Vector.getElem_zipWith, Vector.getElem_ofFn,
              Vector.getElem_replicate, headPos, tailPos, headByte, tailByte, if_true] at lane
            contradiction
        exact ih (i+16) (UInt32.le_iff_toNat_le.mpr (by omega)) (by omega)
      · exact ⟨i, rfl, lo⟩
    · exact ⟨i, by simp [room], lo⟩

def runeCandidateCount (src : Array UInt8) (gap : UInt32) : UInt32 :=
  if gap < src.size.toUInt32 then src.size.toUInt32 - gap else 0

private theorem short_spec (src : Array UInt8) (a b : UInt8) (gap k : UInt32) (fuel : Nat)
    (bound : k ≤ runeCandidateCount src gap) (before : ∀ j < k, ¬runePairAt src a b gap j)
    (stop : k = runeCandidateCount src gap ∨ runePairAt src a b gap k) (enough : k.toNat < fuel) :
    text_find_short_rune src a b gap fuel = some
      (if k == runeCandidateCount src gap then .None else .Some k) := by
  let n := runeCandidateCount src gap
  have fits : n.toNat + gap.toNat < 2^32 := by
    dsimp [n, runeCandidateCount]; split
    · rename_i h
      rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_of_lt h)]
      have := UInt32.lt_iff_toNat_lt.mp h
      have := src.size.toUInt32.toNat_lt
      omega
    · simpa using gap.toNat_lt
  obtain ⟨p, blocks, pk⟩ := pair_blocks src a b gap n k bound fits stop 0 fuel UInt32.zero_le (by simpa using enough)
  have tail := Bytes.scan_to (text_find_short_rune.loop2 src a b gap n)
    (fun j => decide (j < n) && (src.getD j.toNat 0 != a || src.getD (j+gap).toNat 0 != b))
    (fun _ _ => rfl) k (fun j hj => by
      have miss := before j hj
      have live : j < n := UInt32.lt_of_lt_of_le hj bound
      by_cases h : src.getD j.toNat 0 = a
      · have diff : src.getD (j+gap).toNat 0 ≠ b := fun eq => miss ⟨h, eq⟩
        simp only [live, decide_true, Bool.true_and, bne_iff_ne.mpr diff, Bool.or_true]
      · simp only [live, decide_true, Bool.true_and, bne_iff_ne.mpr h, Bool.true_or])
    (by rcases stop with end_ | ⟨h,t⟩
        · change k = n at end_; simp [end_]
        · simp only [h, t, bne_self_eq_false, Bool.false_or, Bool.and_false]) fuel p pk (by omega)
  unfold text_find_short_rune
  simp only [decide_eq_true_eq]
  change (do
    let j ← text_find_short_rune.loop1 src gap n (splat a) (splat b) 0 fuel
    let j ← text_find_short_rune.loop2 src a b gap n j fuel
    pure (if j == n then Option_u32.None else .Some j)) = _
  simp only [blocks, bind, Option.bind, tail, pure, Pure.pure, n]

/-- An ASCII target stops at its first byte, or the end of the string. -/
theorem index_rune_ascii (src : Array UInt8) (v k : UInt32) (fuel : Nat)
    (ascii : v < 128) (bound : k ≤ src.size.toUInt32)
    (before : ∀ j : UInt32, j < k → src.getD j.toNat 0 ≠ v.toUInt8)
    (stop : k = src.size.toUInt32 ∨ src.getD k.toNat 0 = v.toUInt8)
    (enough : k.toNat < fuel) :
    strings_index_rune src v fuel = some (if k == src.size.toUInt32 then .None else .Some k) := by
  have count : runeCandidateCount src 0 = src.size.toUInt32 := by
    unfold runeCandidateCount
    split
    · simp
    · rename_i h; exact UInt32.le_antisymm UInt32.zero_le (UInt32.not_lt.mp h)
  have run := short_spec src v.toUInt8 v.toUInt8 0 k fuel (by simpa [count] using bound)
    (by simpa [runePairAt] using before) (by simpa [runePairAt, count] using stop) enough
  simpa [strings_index_rune, ascii, count] using run

-- Recover both bytes of a two-byte Unicode sequence from its scalar.
private theorem rune_pair_encoding (a b : UInt8) (v : UInt32)
    (seq : Oak.Utf8Validity.Seq [a.toNat,b.toNat] v.toNat) :
    a = ((192 : UInt32) ||| (v >>> (6 : UInt32))).toUInt8 ∧
    b = ((128 : UInt32) ||| (v &&& (63 : UInt32))).toUInt8 := by
  have bounds : 194 ≤ a.toNat ∧ a.toNat ≤ 223 ∧ 128 ≤ b.toNat ∧ b.toNat ≤ 191 ∧
      v.toNat = (a.toNat-192)*64 + (b.toNat-128) := by
    generalize ha : a.toNat = x at *
    generalize hb : b.toNat = y at *
    generalize hv : v.toNat = z at *
    cases seq <;> simp_all [Oak.Utf8Validity.scalar2]
  have pack : ∀ (head : Fin 30) (tail : Fin 64),
      let value := ((head.val+2)*64+tail.val).toUInt32
      (head.val+194).toUInt8 = ((192 : UInt32) ||| (value >>> (6 : UInt32))).toUInt8 ∧
        (tail.val+128).toUInt8 = ((128 : UInt32) ||| (value &&& (63 : UInt32))).toUInt8 := by
    decide +kernel
  have inv := pack ⟨a.toNat-194, by omega⟩ ⟨b.toNat-128, by omega⟩
  have val : (a.toNat-194+2)*64 + (b.toNat-128) = v.toNat := by omega
  dsimp only at inv
  rw [val, show a.toNat-194+194 = a.toNat by omega, show b.toNat-128+128 = b.toNat by omega] at inv
  simpa using inv

/-- Two-byte UTF-8 search stops at the first adjacent lead/continuation pair
encoding the queried scalar. The final unpaired byte cannot start a match. -/
theorem index_rune_two (src : Array UInt8) (v k : UInt32) (fuel : Nat)
    (lo : ¬ v < 128) (hi : v < 2048) (a b : UInt8)
    (seq : Oak.Utf8Validity.Seq [a.toNat,b.toNat] v.toNat)
    (bound : k ≤ runeCandidateCount src 1) (before : ∀ j < k, ¬runePairAt src a b 1 j)
    (stop : k = runeCandidateCount src 1 ∨ runePairAt src a b 1 k) (enough : k.toNat < fuel) :
    strings_index_rune src v fuel = some (if k == runeCandidateCount src 1 then .None else .Some k) := by
  obtain ⟨h,t⟩ := rune_pair_encoding a b v seq
  simpa [strings_index_rune, lo, hi, ← h, ← t] using short_spec src a b 1 k fuel bound before stop enough

theorem index_rune_invalid (src : Array UInt8) (v : UInt32) (fuel : Nat)
    (invalid : ¬ Oak.Utf8Validity.ScalarValue v.toNat) :
    strings_index_rune src v fuel = some .None := by
  unfold Oak.Utf8Validity.ScalarValue at invalid
  have high : ¬ v.toNat < 128 := by omega
  have wider : ¬ v.toNat < 2048 := by omega
  simp [strings_index_rune, wider, utf8_pkg_is_scalar, UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le,
    high]
  intro _ _
  omega

/-- Count encoded bytes preceding the first matching scalar. On a miss the
cursor is at the end and the flag is false. -/
def runeStop (value : Nat) (offset : Nat) : List (List Nat × Nat) → Nat × Bool
  | [] => (offset, false)
  | (bs, u) :: tail =>
    if u = value then (offset, true) else runeStop value (offset + bs.length) tail

private theorem rune_scan (src : Array UInt8) (v : UInt32) (sizeFits : src.size < 2^32)
    (pieces : List (List Nat × Nat)) (pos : UInt32) (fuel : Nat)
    (bound : pos.toNat ≤ src.size) (enough : pieces.length < fuel)
    (decoded : ∀ p ∈ pieces, Oak.Utf8Validity.Seq p.1 p.2)
    (input : (src.toList.map UInt8.toNat).drop pos.toNat = pieces.flatMap Prod.fst) :
    strings_index_rune.loop1 v src pos false fuel =
      some ((runeStop v.toNat pos.toNat pieces).1.toUInt32, (runeStop v.toNat pos.toNat pieces).2) := by
  have sz : src.size.toUInt32.toNat = src.size := Nat.mod_eq_of_lt sizeFits
  induction pieces generalizing pos fuel with
  | nil =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have extent := congrArg List.length input
      simp only [List.length_drop, List.length_map, Array.length_toList, List.flatMap_nil, List.length_nil] at extent
      have done_ : ¬ pos < src.size.toUInt32 := by rw [UInt32.lt_iff_toNat_lt, sz]; omega
      simp [strings_index_rune.loop1, done_, runeStop]
  | cons p tail ih =>
    obtain ⟨bs, u⟩ := p
    have seq := decoded (bs,u) (by simp)
    simp only [List.flatMap_cons] at input
    have width := (Oak.Utf8Validity.seq_length_bounds seq).1
    change 1 ≤ bs.length at width
    have extent := congrArg List.length input
    simp only [List.length_drop, List.length_map, Array.length_toList, List.length_append] at extent
    have live : pos < src.size.toUInt32 := UInt32.lt_iff_toNat_lt.mpr (by omega)
    have advance : (pos.toNat + bs.length).toUInt32.toNat = pos.toNat + bs.length :=
      Nat.mod_eq_of_lt (by omega)
    cases fuel with
    | zero => omega
    | succ fuel =>
      have read := utf8_validated_scalar_spec src pos fuel sizeFits seq input
      rw [strings_index_rune.loop1]
      by_cases hit : u = v.toNat
      · cases fuel with
        | zero => simp at enough
        | succ fuel => simp [live, read, strings_index_rune.loop1, runeStop, hit]
      · have small := (Oak.Utf8Validity.seq_yields_scalar seq).1
        have miss : u.toUInt32 ≠ v := fun eq => hit (by
          have cast : u.toUInt32.toNat = u := Nat.mod_eq_of_lt (by omega)
          rw [← eq, cast])
        have rest := ih (pos.toNat + bs.length).toUInt32 fuel (by omega) (by simpa using enough)
          (fun q hq => decoded q (by simp [hq]))
          (by rw [advance, ← List.drop_drop, input]; simp)
        rw [advance] at rest
        simp only [live, decide_true, Bool.not_false, Bool.and_self, if_true, read, bind, Option.bind,
          beq_eq_false_iff_ne.mpr miss, pure, Pure.pure, runeStop, hit, if_false]
        exact rest

/-- For every decomposition into well-formed UTF-8 sequences, a three- or four-byte
scalar search selects the byte offset of the first matching sequence. -/
theorem index_rune_multibyte (src : Array UInt8) (v : UInt32) (fuel : Nat)
    (wide : ¬ v < 2048) (scalar : Oak.Utf8Validity.ScalarValue v.toNat)
    (pieces : List (List Nat × Nat)) (sizeFits : src.size < 2^32) (enough : pieces.length < fuel)
    (decoded : ∀ p ∈ pieces, Oak.Utf8Validity.Seq p.1 p.2)
    (input : src.toList.map UInt8.toNat = pieces.flatMap Prod.fst) :
    strings_index_rune src v fuel = some
      (if (runeStop v.toNat 0 pieces).2 then .Some (runeStop v.toNat 0 pieces).1.toUInt32 else .None) := by
  have good : utf8_pkg_is_scalar v fuel = some true := by
    apply (Utf8.is_scalar_iff v fuel).mpr
    unfold Oak.Utf8Validity.ScalarValue at scalar
    omega
  have run := rune_scan src v sizeFits pieces 0 fuel (by simp) enough decoded (by simpa using input)
  have nonAscii : ¬ v < 128 := fun h => wide (UInt32.lt_trans h (by decide))
  simp [strings_index_rune, nonAscii, wide, good, run]

end Oak.Stdlib.Strings
