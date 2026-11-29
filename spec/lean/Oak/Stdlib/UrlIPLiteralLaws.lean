import Oak.Stdlib.UrlLaws

namespace Oak.Stdlib.Url

/-- The decimal-octet grammar expressed using the unbounded base-ten value.
A multi-digit spelling starts with a nonzero digit. -/
def DecimalOctet (src : Array UInt8) : Prop :=
  1 ≤ src.size ∧ src.size ≤ 3 ∧
  (∀ i, i < src.size → 48 ≤ (src.getD i 0).toNat ∧ (src.getD i 0).toNat ≤ 57) ∧
  (1 < src.size → (src.getD 0 0).toNat ≠ 48) ∧ decimalValue src 0 src.size 0 ≤ 255

theorem decimal_octet_exact (src : Array UInt8) (fuel : Nat) (size : src.size < 2^32) :
    url_dec_octet_ok src fuel = some true ↔ DecimalOctet src := by
  have hn : src.size.toUInt32.toNat = src.size := by simp [Nat.mod_eq_of_lt size]
  by_cases empty : src.size = 0
  · simp [url_dec_octet_ok, DecimalOctet, empty]
  by_cases big : 3 < src.size
  · have h : (3 : UInt32) < src.size.toUInt32 := UInt32.lt_iff_toNat_lt.mpr (by simpa [hn] using big)
    simp [url_dec_octet_ok, h, DecimalOctet, Nat.not_le.mpr big]
  have width : src.size = 1 ∨ src.size = 2 ∨ src.size = 3 := by omega
  rcases width with h | h | h <;>
    simp [url_dec_octet_ok, DecimalOctet, h, decimalValue, url_is_digit,
      Nat.forall_lt_succ_right, UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt,
      ← UInt8.toNat_inj, bind, Option.bind, pure, Pure.pure]
  all_goals repeat' split
  all_goals simp_all [Bool.and_eq_true, Bool.or_eq_true, ← UInt8.toNat_inj]
  all_goals omega

/-- A field ends at the first period or at the end of the literal. -/
private def FieldEnd (src : Array UInt8) (start stop cut : Nat) : Prop :=
  start ≤ cut ∧ cut ≤ stop ∧ (cut = stop ∨ src.getD cut 0 = 46) ∧
    ∀ j, start ≤ j → j < cut → src.getD j 0 ≠ 46

private theorem field_end_unique {src : Array UInt8} {start stop a b : Nat}
    (left : FieldEnd src start stop a) (right : FieldEnd src start stop b) : a = b := by
  obtain ⟨la, ha, ea, pa⟩ := left
  obtain ⟨lb, hb, eb, pb⟩ := right
  rcases Nat.lt_trichotomy a b with less | eq | greater
  · exact False.elim ((pb a la less) (ea.resolve_left (by omega)))
  · exact eq
  · exact False.elim ((pa b lb greater) (eb.resolve_left (by omega)))

private theorem inc_nat (i limit : UInt32) (lt : i < limit) : (i + 1).toNat = i.toNat + 1 := by
  have := UInt32.lt_iff_toNat_lt.mp lt
  have := limit.toNat_lt
  rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 by decide, Nat.mod_eq_of_lt (by omega)]

private theorem field_scan (src : Array UInt8) (start stop : UInt32) (fuel : Nat)
    (inside : start.toNat ≤ stop.toNat) (enough : stop.toNat - start.toNat < fuel) :
    ∃ cut, url_ipv4_tail_ok.loop2 src stop start fuel = some cut ∧
      FieldEnd src start.toNat stop.toNat cut.toNat := by
  induction fuel generalizing start with
  | zero => omega
  | succ f ih =>
    by_cases lt : start < stop
    · have ltNat := UInt32.lt_iff_toNat_lt.mp lt
      by_cases dot : src.getD start.toNat 0 = 46
      · exact ⟨start, by simp at dot; simp [url_ipv4_tail_ok.loop2, dot], Nat.le_refl _, inside, Or.inr dot,
          fun j lo hi => by omega⟩
      · have inc := inc_nat _ _ lt
        obtain ⟨cut, scan, lo, hi, last, before⟩ := ih (start+1) (by omega) (by omega)
        refine ⟨cut, ?_, by omega, hi, last, ?_⟩
        · simp at dot
          simpa [url_ipv4_tail_ok.loop2, lt, dot] using scan
        · intro j s e
          by_cases eq : j = start.toNat
          · simpa [eq] using dot
          · exact before j (by omega) e
    · have eq : start = stop := UInt32.toNat_inj.mp (by
        rw [UInt32.lt_iff_toNat_lt] at lt; omega)
      exact ⟨start, by simp [url_ipv4_tail_ok.loop2, lt], Nat.le_refl _, inside,
        Or.inl (eq ▸ rfl), fun j lo hi => by omega⟩

/-- Grammar for a sequence of exactly n decimal octets with literal periods
between them. Each field is a range in the original input. -/
def DottedOctets (src : Array UInt8) (start stop : Nat) : Nat → Prop
  | 0 => False
  | n + 1 => ∃ cut, FieldEnd src start stop cut ∧ DecimalOctet (src.extract start cut) ∧
      (if n = 0 then cut = stop else cut < stop ∧ DottedOctets src (cut+1) stop n)
termination_by n => n

private theorem dotted_at_cut (src : Array UInt8) (start stop cut n : Nat)
    (field : FieldEnd src start stop cut) :
    DottedOctets src start stop (n+1) ↔ DecimalOctet (src.extract start cut) ∧
      (if n = 0 then cut = stop else cut < stop ∧ DottedOctets src (cut+1) stop n) := by
  rw [DottedOctets]
  exact ⟨fun ⟨other, h, rest⟩ => field_end_unique h field ▸ rest,
    fun rest => ⟨cut, field, rest⟩⟩

private def tailAccepted (stop : UInt32) (state : UInt32 × UInt32 × Bool) : Bool :=
  state.2.2 && state.1 == stop

private theorem octet_total (src : Array UInt8) (fuel : Nat) :
    ∃ good, url_dec_octet_ok src fuel = some good := by
  simp only [url_dec_octet_ok, url_is_digit, bind, Option.bind, pure, Pure.pure]
  all_goals repeat' split
  all_goals exact ⟨_, rfl⟩

private theorem tail_step (src : Array UInt8) (at_ stop count cut : UInt32) (fuel : Nat)
    (good : Bool) (room : count < 4)
    (scan : url_ipv4_tail_ok.loop2 src stop at_ fuel = some cut)
    (field : url_dec_octet_ok (src.extract at_.toNat cut.toNat) fuel = some good) :
    url_ipv4_tail_ok.loop1 src stop at_ count true (fuel+1) =
      (if count+1 < 4 then
        if good && decide (cut < stop) then url_ipv4_tail_ok.loop1 src stop (cut+1) (count+1) true fuel
        else url_ipv4_tail_ok.loop1 src stop cut (count+1) false fuel
       else url_ipv4_tail_ok.loop1 src stop cut (count+1) good fuel) := by
  rw [url_ipv4_tail_ok.loop1]
  cases good <;> by_cases h : count+1 < 4 <;> by_cases k : cut < stop <;>
    simp [room, scan, field, h, k]

private theorem tail_fields (src : Array UInt8) (size : src.size < 2^32) (stop : UInt32)
    (n : Nat) (at_ count : UInt32) (fuel : Nat) (inside : at_.toNat ≤ stop.toNat)
    (left : count.toNat + n = 3) (enough : stop.toNat - at_.toNat + n + 2 < fuel) :
    (url_ipv4_tail_ok.loop1 src stop at_ count true fuel).map (tailAccepted stop) = some true ↔
      DottedOctets src at_.toNat stop.toNat (n+1) := by
  induction n generalizing at_ count fuel
  all_goals
    obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show fuel ≠ 0 by omega)
    obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show f ≠ 0 by omega)
    obtain ⟨cut, scan, field⟩ := field_scan src at_ stop (f+1) inside (by omega)
    obtain ⟨good, dec⟩ := octet_total (src.extract at_.toNat cut.toNat) (f+1)
    have small : (src.extract at_.toNat cut.toNat).size < 2^32 := by simp; omega
    have grammar := decimal_octet_exact _ (f+1) small
    rw [dec] at grammar
    simp only [Option.some.injEq] at grammar
    have room : count < 4 := UInt32.lt_iff_toNat_lt.mpr (show count.toNat < 4 by omega)
    have inc := inc_nat _ _ room
    rw [tail_step _ _ _ _ _ _ _ room scan dec, dotted_at_cut _ _ _ _ _ field, ← grammar]
  case zero =>
    have four : count + 1 = (4 : UInt32) := UInt32.toNat_inj.mp (by simp [inc]; omega)
    cases good <;> simp [four, url_ipv4_tail_ok.loop1, tailAccepted, UInt32.toNat_inj]
  case succ n ih =>
    have more : count+1 < 4 := UInt32.lt_iff_toNat_lt.mpr (show (count+1).toNat < 4 by omega)
    cases good <;> by_cases sep : cut < stop
    all_goals simp only [if_pos more, Nat.add_one_ne_zero, if_false, Bool.false_eq_true,
      Bool.false_and, Bool.true_and, false_and, true_and]
    all_goals try (solve | simp [sep, ← UInt32.lt_iff_toNat_lt, url_ipv4_tail_ok.loop1, tailAccepted])
    have next := inc_nat _ _ sep
    have bounds := field.1
    have lt := UInt32.lt_iff_toNat_lt.mp sep
    simpa [next, lt, sep] using ih (cut+1) (count+1) (f+1) (by omega) (by omega) (by omega)

/-- Every IPv4 tail the extracted scanner accepts consists of exactly four
canonical decimal octets separated by periods, and all such tails succeed. -/
theorem ipv4_tail_exact (src : Array UInt8) (start stop : UInt32) (fuel : Nat)
    (size : src.size < 2^32) (inside : start ≤ stop)
    (enough : stop.toNat - start.toNat + 5 < fuel) :
    url_ipv4_tail_ok src start stop fuel = some true ↔ DottedOctets src start.toNat stop.toNat 4 := by
  have h := tail_fields src size stop 3 start 0 fuel (UInt32.le_iff_toNat_le.mp inside) (by decide) enough
  cases run : url_ipv4_tail_ok.loop1 src stop start 0 true fuel with
  | none => simpa [url_ipv4_tail_ok, run] using h
  | some triple => rcases triple with ⟨cut, count, valid⟩; simpa [url_ipv4_tail_ok, run, tailAccepted] using h

private theorem group_elision (compressed : Bool) (groups : UInt32) :
    (if compressed then decide (groups < 8) else groups == 8) = true ↔
      ∃ missing : Nat, groups.toNat + missing = 8 ∧ (compressed = true ↔ 0 < missing) := by
  cases compressed
  · simp [← UInt32.toNat_inj]
  · simp only [if_true, decide_eq_true_eq, UInt32.lt_iff_toNat_lt, UInt32.reduceToNat,
      true_iff]
    constructor
    · intro h; exact ⟨8 - groups.toNat, by omega, by omega⟩
    · rintro ⟨_, _, _⟩; omega

/-- After scanning a candidate, acceptance requires reaching its end with
eight explicit or elided groups. A double colon elides at least one group. -/
theorem ipv6_group_accounting (src : Array UInt8) (start stop : UInt32) (fuel : Nat)
    (nonempty : start < stop) (width : stop-start ≤ 45) :
    let leading := (decide (2 ≤ stop-start) && (src.getD start.toNat 0 == 58)) &&
      (src.getD (start+1).toNat 0 == 58)
    let first := if leading then start+2 else start
    ∀ (compressed : Bool) (at_ groups : UInt32) (valid : Bool),
      url_ipv6_ok.loop1 src stop leading first 0 true fuel = some (compressed, at_, groups, valid) →
      (url_ipv6_ok src start stop fuel = some true ↔ valid = true ∧ at_ = stop ∧
        ∃ missing : Nat, groups.toNat + missing = 8 ∧ (compressed = true ↔ 0 < missing)) := by
  intro leading first compressed at_ groups valid scan
  have n : ¬stop ≤ start := fun h => by
    have := UInt32.lt_iff_toNat_lt.mp nonempty; have := UInt32.le_iff_toNat_le.mp h; omega
  have w : ¬(45 : UInt32) < stop-start := fun h => by
    have := UInt32.le_iff_toNat_le.mp width; have := UInt32.lt_iff_toNat_lt.mp h; omega
  dsimp only [first, leading] at scan
  simp only [url_ipv6_ok, decide_eq_false n, decide_eq_false w, Bool.false_or, Bool.false_eq_true,
    if_false]
  rw [scan]
  simp only [bind, Option.bind, pure, Pure.pure, Option.some.injEq, Bool.and_eq_true, beq_iff_eq,
    group_elision, and_assoc]

end Oak.Stdlib.Url
