import Oak.Stdlib.Utf8VectorScanLaws
import Oak.Utf8Locate

/-! # The extracted UTF-8 vector error locator -/
namespace Oak.Stdlib.Utf8Vector

open Oak.Utf8Blocks Oak.Utf8Locate
open Oak.Stdlib.Utf8 (vectorBytes ErrorOffset)
open Oak.Simd (Bytes16)

local notation "H1" => Bytes16.load table_high1 0
local notation "L1" => Bytes16.load table_low1 0
local notation "H2" => Bytes16.load table_high2 0

private theorem ascii_block_bridge (src : Array UInt8) (a : UInt32) (fuel : Nat) :
    ascii_block src a fuel = Utf8.utf8_pkg_ascii_block src a fuel := rfl

private theorem step_bridge (src : Array UInt8) (a : UInt32) (fuel : Nat) :
    step src a fuel = Utf8.utf8_pkg_step src a fuel := rfl

private theorem ascii_blocks_bridge (src : Array UInt8) (a : UInt32) (fuel : Nat) :
    ascii_end.loop1 src a fuel = Utf8.utf8_pkg_ascii_end.loop1 src a fuel := by
  induction fuel generalizing a with
  | zero => rfl
  | succ fuel ih =>
    simp only [ascii_end.loop1, Utf8.utf8_pkg_ascii_end.loop1, ascii_block_bridge, ih]

private theorem ascii_tail_bridge (src : Array UInt8) (a : UInt32) (fuel : Nat) :
    ascii_end.loop2 src a fuel = Utf8.utf8_pkg_ascii_end.loop2 src a fuel := by
  induction fuel generalizing a with
  | zero => rfl
  | succ fuel ih => simp only [ascii_end.loop2, Utf8.utf8_pkg_ascii_end.loop2, ih]

private theorem ascii_end_bridge (src : Array UInt8) (a : UInt32) (fuel : Nat) :
    ascii_end src a fuel = Utf8.utf8_pkg_ascii_end src a fuel := by
  simp only [ascii_end, Utf8.utf8_pkg_ascii_end, ascii_blocks_bridge, ascii_tail_bridge]

private theorem error_loop_bridge (src : Array UInt8) (a found : UInt32) (stop : Bool) (fuel : Nat) :
    scalar_error_at.loop1 src a found stop fuel =
      Utf8.utf8_pkg_scalar_error_at.loop1 src a found stop fuel := by
  induction fuel generalizing a found stop with
  | zero => rfl
  | succ fuel ih =>
    simp only [scalar_error_at.loop1, Utf8.utf8_pkg_scalar_error_at.loop1, step_bridge, ih]

private theorem locator_bridge (src : Array UInt8) (a : UInt32) (fuel : Nat) :
    first_error_at src a fuel = Utf8.utf8_pkg_first_error_at src a fuel := by
  simp only [first_error_at, Utf8.utf8_pkg_first_error_at, scalar_error_at,
    Utf8.utf8_pkg_scalar_error_at, ascii_end_bridge, error_loop_bridge]

private theorem rewind_bridge (src : Array UInt8) (off n start : UInt32) (fuel : Nat) :
    locate_from.loop1 src off n start fuel = Utf8.utf8_pkg_locate_from.loop1 src off n start fuel := by
  induction fuel generalizing start with
  | zero => rfl
  | succ fuel ih => simp only [locate_from.loop1, Utf8.utf8_pkg_locate_from.loop1, ih]

private theorem restart (src : Array UInt8) (sizeFits : src.size < 2^32)
    (r off : UInt32) (result : ErrorOffset src 0 r.toNat) (b fuel : Nat)
    (pos : off.toNat = 16*b) (fits : 16*b ≤ src.size) (enough : src.size+1 < fuel)
    {s : St} (clean : Clean (vectorBytes src) b s) : locate_from src off fuel = some r := by
  have can := clean_prefix clean (by simpa [vectorBytes] using fits)
  obtain ⟨q, ran, atQ, _⟩ := Utf8.first_error_spec src fuel sizeFits enough
  have bridge : locate_from src off fuel = Utf8.utf8_pkg_locate_from src off fuel := by
    simp only [locate_from, Utf8.utf8_pkg_locate_from, rewind_bridge, locator_bridge]
  rw [bridge, Utf8.locate_from_spec src off fuel sizeFits enough (by omega)
    (by simpa [pos] using can.2), ran, UInt32.toNat_inj.mp (atQ.unique result)]

private theorem same_tail (src : Array UInt8) (n off i : UInt32) (tail : Array UInt8) (fuel : Nat) :
    locate.loop3 src n off tail i fuel = valid.loop3 src n off tail i fuel := by
  induction fuel generalizing tail i with
  | zero => rfl
  | succ fuel ih => simp only [locate.loop3, valid.loop3, ih]

private theorem any_new (s : St) (mask : V) (clear : vany s.error = false) :
    vany (vor s.error mask) = vany mask := by
  apply Bool.eq_iff_iff.mpr
  simp [vany_vor, clear]

private theorem any_final (s : St) (mask inc : V) (clear : vany s.error = false) :
    vany (vor (vor s.error mask) inc) = vany (vor mask inc) := by
  apply Bool.eq_iff_iff.mpr
  simp [vany_vor, clear]

private abbrev GroupLoop (src : Array UInt8) :=
  locate.loop1 src H1 L1 H2 (pack maxima) (pack highBit) (pack zero)

private abbrev BlockLoop (src : Array UInt8) :=
  locate.loop2 src H1 L1 H2 (pack maxima) (pack highBit) (pack zero)

private theorem group_done (src : Array UInt8) (p i : Bytes16) (off r : UInt32) (fuel : Nat) :
    GroupLoop src p i off r true (fuel+1) = some (p,i,off,r,true) := by simp [GroupLoop, locate.loop1]

private theorem block_done (src : Array UInt8) (p i : Bytes16) (off r : UInt32) (fuel : Nat) :
    BlockLoop src p i off r true (fuel+1) = some (p,i,off,r,true) := by simp [BlockLoop, locate.loop2]

/-- A finished loop either found the first error or reached its last block
with every earlier lane clear. -/
private inductive ScanState (src : Array UInt8) (b : Nat) (r : UInt32) :
    (Bytes16 × Bytes16 × UInt32 × UInt32 × Bool) → Prop
  | found (p i : Bytes16) (off : UInt32) : ScanState src b r (p,i,off,r,true)
  | reached (s : St) (clean : Clean (vectorBytes src) b s) :
      ScanState src b r (pack s.prev, pack s.incomplete, (16*b).toUInt32, src.size.toUInt32, false)

private theorem group_next (src : Array UInt8) (sizeFits : src.size < 2^32) (s : St)
    (b : Nat) (off : UInt32) (fuel : Nat) (pos : off.toNat = 16*b)
    (fits : 16*b + 64 ≤ src.size) (clear : vany s.error = false) :
    let t := groupStep (vectorBytes src) b s
    GroupLoop src (pack s.prev) (pack s.incomplete) off src.size.toUInt32 false (fuel+1) =
      if vany t.error then do
        let r ← locate_from src off fuel
        GroupLoop src (pack s.prev) (pack t.incomplete) off r true fuel
      else GroupLoop src (pack t.prev) (pack t.incomplete) (off+64) src.size.toUInt32 false fuel := by
  have n : src.size.toUInt32.toNat = src.size := Nat.mod_eq_of_lt sizeFits
  have aligned (blocks : Nat) (delta : UInt32) (bytes : delta.toNat = 16*blocks)
      (inGroup : blocks ≤ 4) : (off+delta).toNat = 16*(b+blocks) := by
    rw [add_offset off delta (by omega), pos, bytes]
    omega
  let bs := vectorBytes src
  let a := blockOf bs b
  let c1 := blockOf bs (b+1)
  let c2 := blockOf bs (b+2)
  let c3 := blockOf bs (b+3)
  dsimp only
  rw [GroupLoop, locate.loop1]
  simp only [Bool.not_false, Bool.true_and, full_guard, n, pos,
    show (64 : UInt32).toNat = 64 from rfl, decide_eq_true fits, if_true, load_block src _ b pos,
    load_block src _ (b+1) (aligned 1 16 rfl (by decide)), load_block src _ (b+2) (aligned 2 32 rfl (by decide)),
    load_block src _ (b+3) (aligned 3 48 rfl (by decide)), pack_or, pack_and, pack_any, groupStep, step64]
  by_cases high : vany (vand (vor (vor a c1) (vor c2 c3)) highBit) = true <;>
    simp only [a,c1,c2,c3,bs] at high <;>
    simp only [high, Bool.false_eq_true, if_true, if_false, check_blocks_spec, bind, Option.bind,
      pure, Pure.pure, pack_sub, pack_any, incomplete, any_new _ _ clear]
  · by_cases raised : vany (checkBlocks s.prev a c1 c2 c3) = true <;> simp only [a, c1, c2, c3, bs] at raised <;>
      simp [raised] <;> cases locate_from src off fuel <;> rfl
  · by_cases raised : vany s.incomplete = true <;>
      simp [raised] <;> cases locate_from src off fuel <;> rfl

private theorem block_next (src : Array UInt8) (sizeFits : src.size < 2^32) (s : St)
    (b : Nat) (off : UInt32) (fuel : Nat) (pos : off.toNat = 16*b)
    (fits : 16*b + 16 ≤ src.size) (clear : vany s.error = false) :
    let t := blockStep (vectorBytes src) b s
    BlockLoop src (pack s.prev) (pack s.incomplete) off src.size.toUInt32 false (fuel+1) =
      if vany t.error then do
        let r ← locate_from src off fuel
        BlockLoop src (pack s.prev) (pack t.incomplete) off r true fuel
      else BlockLoop src (pack t.prev) (pack t.incomplete) (off+16) src.size.toUInt32 false fuel := by
  have n : src.size.toUInt32.toNat = src.size := Nat.mod_eq_of_lt sizeFits
  let input := blockOf (vectorBytes src) b
  dsimp only
  rw [BlockLoop, locate.loop2]
  simp only [Bool.not_false, Bool.true_and, full_guard, n, pos,
    show (16 : UInt32).toNat = 16 from rfl, decide_eq_true fits, if_true, load_block src _ b pos,
    pack_and, pack_any, blockStep, Oak.Utf8Blocks.step]
  by_cases high : vany (vand input highBit) = true <;>
    simp only [input] at high <;>
    simp only [high, Bool.false_eq_true, if_true, if_false, stepChecked, stepAscii, check_block_spec,
      bind, Option.bind, pure, Pure.pure, pack_sub, pack_any, incomplete, any_new _ _ clear]
  · by_cases raised : vany (checkBlock s.prev input) = true <;> simp only [input] at raised <;>
      simp [raised] <;> cases locate_from src off fuel <;> rfl
  · by_cases raised : vany s.incomplete = true <;>
      simp [raised] <;> cases locate_from src off fuel <;> rfl

private abbrev Frame := Bytes16 × Bytes16 × UInt32 × UInt32 × Bool
private abbrev ScanLoop := Bytes16 → Bytes16 → UInt32 → UInt32 → Bool → Nat → Option Frame

/-- Both vector loops stop on exactly the same conditions. Each successful
iteration advances by its stride; a failed iteration restarts from its
own byte offset and carries the scalar result across the terminating test. -/
private theorem scan_run (src : Array UInt8) (sizeFits : src.size < 2^32) (r : UInt32)
    (result : ErrorOffset src 0 r.toNat) (loop : ScanLoop) (advance : Nat → St → St)
    (stride : Nat) (delta : UInt32) (width : delta.toNat = 16*stride)
    (stop : ∀ p i off fuel, loop p i off r true (fuel+1) = some (p,i,off,r,true))
    (limit : ∀ p i off fuel, src.size < off.toNat+16*stride →
      loop p i off src.size.toUInt32 false (fuel+1) = some (p,i,off,src.size.toUInt32,false))
    (next : ∀ s b off fuel, off.toNat = 16*b → 16*(b+stride) ≤ src.size → vany s.error = false →
      loop (pack s.prev) (pack s.incomplete) off src.size.toUInt32 false (fuel+1) =
        if vany (advance b s).error then do
          let found ← locate_from src off fuel
          loop (pack s.prev) (pack (advance b s).incomplete) off found true fuel
        else loop (pack (advance b s).prev) (pack (advance b s).incomplete) (off+delta) src.size.toUInt32 false fuel)
    (preserves : ∀ b s, Clean (vectorBytes src) b s → Inv (advance b s) ∧
        Equiv (advance b s) (ref (vectorBytes src) (b+stride)))
    (count b fuel : Nat) (s : St) (off : UInt32) (clean : Clean (vectorBytes src) b s)
    (pos : off.toNat = 16*b) (span : 16*(b+stride*count) ≤ src.size)
    (end_ : src.size < 16*(b+stride*count+stride)) (enough : src.size+1+count < fuel) :
    ∃ frame, loop (pack s.prev) (pack s.incomplete) off src.size.toUInt32 false fuel = some frame ∧
      ScanState src (b+stride*count) r frame := by
  induction count generalizing b fuel s off with
  | zero =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [Nat.mul_zero, Nat.add_zero] at span end_ ⊢
      have finish := limit (pack s.prev) (pack s.incomplete) off fuel (by omega)
      exact ⟨_, finish, by simpa [←pos] using ScanState.reached (src := src) (b := b) (r := r) s clean⟩
  | succ count ih =>
    rw [Nat.mul_succ, show b+(stride*count+stride) = b+stride+stride*count by omega] at span end_ ⊢
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [next s b off fuel pos (by omega) clean.2.2]
      by_cases bad : vany (advance b s).error = true
      · rw [if_pos bad, restart src sizeFits r off result b fuel pos (by omega) (by omega) clean]
        cases fuel with
        | zero => omega
        | succ fuel => exact ⟨_, stop _ _ _ fuel, .found ..⟩
      · rw [if_neg bad]
        have state := preserves b s clean
        apply ih (b+stride) fuel (advance b s) (off+delta)
          ⟨state.1, state.2, by simpa using bad⟩ _ span end_ (by omega)
        rw [add_offset off delta (by omega), width, pos]
        omega

private theorem group_limit (src : Array UInt8) (sizeFits : src.size < 2^32)
    (p i : Bytes16) (off : UInt32) (fuel : Nat) (end_ : src.size < off.toNat+16*4) :
    GroupLoop src p i off src.size.toUInt32 false (fuel+1) = some (p,i,off,src.size.toUInt32,false) := by
  have n : src.size.toUInt32.toNat = src.size := Nat.mod_eq_of_lt sizeFits
  rw [GroupLoop, locate.loop1]
  simp [full_guard, n, show ¬off.toNat+64 ≤ src.size by omega]

private theorem block_limit (src : Array UInt8) (sizeFits : src.size < 2^32)
    (p i : Bytes16) (off : UInt32) (fuel : Nat) (end_ : src.size < off.toNat+16*1) :
    BlockLoop src p i off src.size.toUInt32 false (fuel+1) = some (p,i,off,src.size.toUInt32,false) := by
  have n : src.size.toUInt32.toNat = src.size := Nat.mod_eq_of_lt sizeFits
  rw [BlockLoop, locate.loop2]
  simp [full_guard, n, show ¬off.toNat+16 ≤ src.size by omega]

/-- When the padded block has no errors, the block program accepts, so the
scalar offset is the view length. On a failing block either representation
uses the scalar restart at the start of that block. -/
private theorem tail_choice (src : Array UInt8) (s : St) (r : UInt32) (q : Nat)
    (atEnd : q = src.size / 16) (clean : Clean (vectorBytes src) q s)
    (validOffset : r = src.size.toUInt32 ↔ Oak.Utf8Validity.Valid (src.toList.map UInt8.toNat)) :
    let t := blockStep (vectorBytes src) q s
    (if vany (vor t.error t.incomplete) then r else src.size.toUInt32) = r := by
  let bs := vectorBytes src
  have len : bs.length = src.size := by simp [bs, vectorBytes]
  have eq := (block_preserves bs q s clean).2
  have full := program_equiv bs
  rw [len, ←atEnd] at full
  dsimp only
  split
  · rfl
  · rename_i noError
    have accept := (program_valid bs).mp ((verdict_of_equiv full).mpr ((verdict_of_equiv eq).mp noError))
    exact (validOffset.mpr (by simpa [bs, vectorBytes, List.map_map, Function.comp_def] using accept)).symm

/-- The early-exit locator extracted from the package returns the same
absolute first-error offset as the scalar scanner on every representable view. -/
theorem locate_eq_first_error (src : Array UInt8) (fuel : Nat) (sizeFits : src.size < 2^32)
    (enough : src.size + 1 + max (src.size / 64) 15 < fuel) :
    locate src fuel = Utf8.utf8_pkg_first_error src fuel := by
  cases fuel with
  | zero => omega
  | succ fuel =>
    let bs := vectorBytes src
    let g := src.size / 64
    let q := src.size / 16
    have arithmetic : 4*g ≤ q ∧ q-4*g < 4 ∧ 16*q ≤ src.size ∧
        src.size < 16*(q+1) := by dsimp [g,q]; omega
    obtain ⟨r, scalar, result, validOffset⟩ := Utf8.first_error_spec src (fuel+1) sizeFits (by omega)
    rw [scalar]
    have start : Clean bs 0 init := ⟨inv_init, Equiv.refl _, by decide⟩
    obtain ⟨frame, group, phase⟩ := scan_run src sizeFits r result (GroupLoop src) (groupStep bs) 4 64 rfl
      (fun p i off => group_done src p i off r) (group_limit src sizeFits)
      (fun s b off f pos fits => group_next src sizeFits s b off f pos (by omega))
      (group_preserves bs) g 0 (fuel+1) init 0 start rfl (by dsimp [g]; omega) (by dsimp [g]; omega)
      (by dsimp [g]; omega)
    simp only [Nat.zero_add] at phase
    have hi : Bytes16.splat 128 = pack highBit := pack_splat _
    have z : Bytes16.splat 0 = pack zero := pack_splat _
    simp only [locate, hi, z, incomplete_table_spec]
    change GroupLoop src (pack zero) (pack zero) 0 src.size.toUInt32 false (fuel+1) = some frame at group
    simp only [GroupLoop] at group
    cases phase with
    | found p i off =>
      have terminal := block_done src p i off r fuel
      simp only [BlockLoop] at terminal
      simp only [group, terminal, bind, Option.bind, Bool.not_true, Bool.false_eq_true, if_false, pure, Pure.pure]
    | reached s clean =>
      have pos : (16*(4*g)).toUInt32.toNat = 16*(4*g) := Nat.mod_eq_of_lt (by omega)
      obtain ⟨frame, block, phase⟩ := scan_run src sizeFits r result (BlockLoop src) (blockStep bs) 1 16 rfl
        (fun p i off => block_done src p i off r) (block_limit src sizeFits)
        (fun s b off f pos fits => block_next src sizeFits s b off f pos (by omega))
        (block_preserves bs) (q-4*g) (4*g) (fuel+1) s _ clean pos (by omega) (by omega) (by omega)
      simp only [Nat.one_mul, show 4*g+(q-4*g)=q by omega] at phase
      simp only [BlockLoop] at block
      cases phase with
      | found p i off =>
        simp only [group, block, bind, Option.bind, Bool.not_true, Bool.false_eq_true, if_false, pure, Pure.pure]
      | reached t clean =>
        have tailPos : (16*q).toUInt32.toNat = 16*q := Nat.mod_eq_of_lt (by omega)
        have copied := tail_run src sizeFits q (16*q).toUInt32 0 (fuel+1) tailPos
          (by change 16*q+0 ≤ src.size; omega) (by change src.size-(16*q+0)<fuel+1; omega)
        have empty_ : tailImage src q 0 = #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] := by rfl
        change valid.loop3 src src.size.toUInt32 (16*q).toUInt32 (tailImage src q 0) 0 (fuel+1) = _ at copied
        rw [empty_] at copied
        have fallback := restart src sizeFits r _ result q (fuel+1) tailPos (by omega) (by omega) clean
        have choose := tail_choice src t r q rfl clean validOffset
        let last := blockOf bs q
        simp only [group, block, bind, Option.bind, Bool.not_false, if_true,
          same_tail, copied, tail_block, pack_and, pack_any]
        by_cases high : vany (vand last highBit) = true <;>
          simp only [last, bs] at high <;>
          simp only [blockStep, Oak.Utf8Blocks.step, high, Bool.false_eq_true, if_true, if_false,
            stepChecked, stepAscii, incomplete, any_final t _ _ clean.2.2] at choose <;>
          simp only [high, Bool.false_eq_true, if_true, if_false, check_block_spec,
            pure, Pure.pure, pack_sub, pack_or, pack_any, fallback]
        · cases flag : vany (vor (checkBlock t.prev (blockOf (vectorBytes src) q))
              (vsubs (blockOf (vectorBytes src) q) maxima)) <;>
            simp only [flag, Bool.false_eq_true, if_false, if_true, Option.some.injEq] at choose ⊢ <;>
            exact choose
        · cases flag : vany (vor t.incomplete zero) <;>
            simp only [flag, Bool.false_eq_true, if_false, if_true, Option.some.injEq] at choose ⊢ <;>
            exact choose

/-- A successful scan returns the length. An unsuccessful scan returns the
first byte of the first ill-formed sequence, including a truncated suffix. -/
theorem locate_spec (src : Array UInt8) (fuel : Nat) (sizeFits : src.size < 2^32)
    (enough : src.size + 1 + max (src.size / 64) 15 < fuel) :
    ∃ r, locate src fuel = some r ∧ ErrorOffset src 0 r.toNat ∧
      (r = src.size.toUInt32 ↔ Oak.Utf8Validity.Valid (src.toList.map UInt8.toNat)) := by
  rw [locate_eq_first_error src fuel sizeFits enough]
  exact Utf8.first_error_spec src fuel sizeFits (by omega)

end Oak.Stdlib.Utf8Vector
