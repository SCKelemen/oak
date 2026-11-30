import Oak.CNFLayout

/-! A constant logical shift publishes its literals from an earlier term row. -/
namespace Oak.CNFShift
open Oak.CNFEmission

private theorem addr (x y : UInt32) (h : x.toNat+y.toNat < 2^32) :
    (x+y).toNat = x.toNat+y.toNat := by rw [UInt32.toNat_add, Nat.mod_eq_of_lt h]

private theorem inc (x : UInt32) (h : x.toNat < 64) :
    (x+1).toNat = x.toNat+1 := addr _ _ (by change x.toNat+1 < 2^32; omega)

private structure Prefix (m a : Array UInt32) (d : Nat) (f : Nat → UInt32) (n : Nat) : Prop where
  size : a.size = m.size
  read : ∀ q, a.getD q 0 = if d ≤ q ∧ q < d+n then f (q-d) else m.getD q 0

private theorem empty (m : Array UInt32) (d : Nat) (f : Nat → UInt32) : Prefix m m d f 0 := by
  refine ⟨rfl, fun q => ?_⟩
  rw [if_neg (by omega)]

private theorem write {m a : Array UInt32} {d n : Nat} {f : Nat → UInt32}
    (h : Prefix m a d f n) (room : d+n < m.size) :
    Prefix m (a.setIfInBounds (d+n) (f n)) d f (n+1) := by
  refine ⟨by simpa using h.size, fun q => ?_⟩
  by_cases eq : d+n = q
  · subst q
    rw [Array.getD_eq_getD_getElem?]
    simp [show d+n < a.size by rw [h.size]; exact room]
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_ne eq, ←Array.getD_eq_getD_getElem?, h.read]
    simp only [show (d ≤ q ∧ q < d+(n+1)) ↔ (d ≤ q ∧ q < d+n) by omega]

private theorem zeroLoop {m : Array UInt32} {d bound : UInt32} {f : Nat → UInt32}
    (room : d.toNat+bound.toNat ≤ m.size) (word : d.toNat+bound.toNat ≤ 2^32)
    (small : bound.toNat ≤ 64) (fuel : Nat) (a : Array UInt32) (i : UInt32)
    (h : Prefix m a d.toNat f i.toNat) (idx : i.toNat ≤ bound.toNat)
    (zeros : ∀ k, i.toNat ≤ k → k < bound.toNat → f k = 0)
    (enough : bound.toNat-i.toNat < fuel) :
    ∃ b, cnf_store_shift.loop1 a bound d i fuel = some (b,bound) ∧ Prefix m b d.toNat f bound.toNat := by
  induction fuel generalizing a i with
  | zero => omega
  | succ fuel ih =>
    by_cases step : i < bound
    · have lt := UInt32.lt_iff_toNat_lt.mp step
      have next := inc i (by omega)
      have w := write h (by omega)
      rw [zeros i.toNat (by omega) lt, ←addr d i (by omega), ←next] at w
      obtain ⟨b,run,done_⟩ := ih _ (i+1) w (by omega) (fun k lo hi => zeros k (by omega) hi) (by omega)
      exact ⟨b, by simpa [cnf_store_shift.loop1, step, BDD_FALSE] using run, done_⟩
    · have eq : i=bound := UInt32.toNat_inj.mp (by have := UInt32.le_iff_toNat_le.mp (UInt32.not_lt.mp step); omega)
      subst i; exact ⟨a, by simp [cnf_store_shift.loop1], h⟩

private theorem sameZero (n d i : UInt32) (a : Array UInt32) (fuel : Nat) :
    cnf_store_shift.loop3 a n d i fuel = cnf_store_shift.loop1 a n d i fuel := by
  induction fuel generalizing a i with
  | zero => rfl
  | succ fuel ih => by_cases h : i<n <;> simp [cnf_store_shift.loop1, cnf_store_shift.loop3, h, ih]

private theorem copyLoop {m : Array UInt32} {source d n : UInt32} {start : Nat} {f : Nat → UInt32}
    (prior : source.toNat+n.toNat ≤ d.toNat) (room : d.toNat+start+n.toNat ≤ m.size)
    (word : d.toNat+start+n.toNat ≤ 2^32) (small : start+n.toNat ≤ 64)
    (values : ∀ j, j < n.toNat → f (start+j) = m.getD (source.toNat+j) 0)
    (fuel : Nat) (a : Array UInt32) (i j : UInt32) (h : Prefix m a d.toNat f i.toNat)
    (index : i.toNat = start+j.toNat) (idx : j.toNat ≤ n.toNat)
    (enough : n.toNat-j.toNat < fuel) :
    ∃ b k, cnf_store_shift.loop2 a n source d i j fuel = some (b,k,n) ∧
      k.toNat = start+n.toNat ∧ Prefix m b d.toNat f k.toNat := by
  induction fuel generalizing a i j with
  | zero => omega
  | succ fuel ih =>
    by_cases step : j<n
    · have lt := UInt32.lt_iff_toNat_lt.mp step
      have ni := inc i (by omega)
      have nj := inc j (by omega)
      have ad := addr source j (by omega)
      have old : a.getD (source+j).toNat 0 = f i.toNat := by
        rw [ad, h.read, if_neg (by omega), index, values j.toNat lt]
      have w := write h (by omega)
      rw [←old, ←addr d i (by omega), ←ni] at w
      obtain ⟨b,k,run,pos,done_⟩ := ih _ (i+1) (j+1) w (by omega) (by omega) (by omega)
      exact ⟨b,k,by simpa [cnf_store_shift.loop2, step] using run,pos,done_⟩
    · have eq : j=n := UInt32.toNat_inj.mp (by have := UInt32.le_iff_toNat_le.mp (UInt32.not_lt.mp step); omega)
      subst j; exact ⟨a,i,by simp [cnf_store_shift.loop2],index,h⟩

/-- First adapt the source row, then shift within the output width. -/
def lane (read : Nat → UInt32) (src w k : Nat) (left : Bool) (i : Nat) : UInt32 :=
  let adapted j := if j < src then read j else 0
  if left then if k ≤ i then adapted (i-k) else 0
  else if i+k < w then adapted (i+k) else 0

private def first (left : Bool) (k : UInt32) : UInt32 := if left then k else 0
private def offset (left : Bool) (k : UInt32) : UInt32 := if left then 0 else k
private def take (sw w start off : UInt32) : UInt32 :=
  let active := if sw < w then sw else w
  let available := if off < active then active-off else 0
  if w-start < available then w-start else available

private theorem takeNat (sw w start off : UInt32) (bounded : start ≤ w) :
    (take sw w start off).toNat = min (w.toNat-start.toNat) (min sw.toNat w.toNat-off.toNat) := by
  have minN (a b : UInt32) : (if a < b then a else b).toNat = min a.toNat b.toNat := by
    split <;> rename_i h <;> rw [UInt32.lt_iff_toNat_lt] at h <;> omega
  have rem (a b : UInt32) : (if b < a then a-b else 0).toNat = a.toNat-b.toNat := by
    split <;> rename_i h
    · exact UInt32.toNat_sub_of_le _ _ (UInt32.le_of_lt h)
    · have := UInt32.le_iff_toNat_le.mp (UInt32.not_lt.mp h); simp; omega
  simp only [take, minN, rem, UInt32.toNat_sub_of_le _ _ bounded]


private theorem pieces (sw w k : UInt32) (left : Bool) (read : Nat → UInt32) (count : k.toNat < w.toNat) :
    let a := first left k
    let off := offset left k
    let n := take sw w a off
    let f := lane read sw.toNat w.toNat k.toNat left
    a.toNat+n.toNat ≤ w.toNat ∧ off.toNat+n.toNat ≤ w.toNat ∧
    (∀ i, i < a.toNat → f i = 0) ∧
    (∀ j, j < n.toNat → f (a.toNat+j) = read (off.toNat+j)) ∧
    (∀ i, a.toNat+n.toNat ≤ i → i < w.toNat → f i = 0) := by
  cases left <;> simp only [first,offset,Bool.false_eq_true,if_false,if_true,UInt32.toNat_zero,
    Nat.zero_add,lane, takeNat _ _ _ _ (show (0:UInt32) ≤ w by exact UInt32.le_iff_toNat_le.mpr (by simp)),
    takeNat _ _ _ _ (show k ≤ w by exact UInt32.le_iff_toNat_le.mpr (by omega))]
  · refine ⟨by omega, by omega, fun i h => by omega, fun j h => ?_, fun i h hi => ?_⟩
    · rw [if_pos (by omega), if_pos (by omega), Nat.add_comm]
    · split <;> rename_i q
      · rw [if_neg (by omega)]
      · rfl
  · refine ⟨by omega, by omega, fun i h => ?_, fun j h => ?_, fun i h hi => ?_⟩
    · rw [if_neg (by omega)]
    · rw [if_pos (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
    · rw [if_pos (by omega), if_neg (by omega)]

abbrev rowBase (l : Layout) (t : UInt32) := l.bits_at+t*64

/-- The actual three loops preserve every arena word outside the output prefix
and publish the mathematically shifted lanes. The earlier source row must be
physically disjoint; an admitted dependency and a nonwrapping term table give
this condition. Sixty-five units of extractor fuel suffice at maximum width. -/
theorem publish (l : Layout) (m : Array UInt32) (t lhs sw w k : UInt32) (left : Bool) (fuel : Nat)
    (width : w.toNat ≤ 64) (count : k.toNat < w.toNat) (enough : w.toNat < fuel)
    (before : (rowBase l lhs).toNat+64 ≤ (rowBase l t).toNat)
    (room : (rowBase l t).toNat+w.toNat ≤ m.size) (word : (rowBase l t).toNat+w.toNat ≤ 2^32) :
    ∃ out, cnf_store_shift l m t lhs sw w k left fuel = some ((),out) ∧ out.size = m.size ∧
      ∀ q, out.getD q 0 = if (rowBase l t).toNat ≤ q ∧ q < (rowBase l t).toNat+w.toNat then
        lane (fun i => m.getD ((rowBase l lhs).toNat+i) 0) sw.toNat w.toNat k.toNat left (q-(rowBase l t).toNat)
        else m.getD q 0 := by
  let d := rowBase l t
  let s := rowBase l lhs
  let a := first left k
  let off := offset left k
  let n := take sw w a off
  let f := lane (fun i => m.getD (s.toNat+i) 0) sw.toNat w.toNat k.toNat left
  have ⟨destFits, srcFits, zero, copy, tail⟩ := pieces sw w k left (fun i => m.getD (s.toNat+i) 0) count
  change a.toNat+n.toNat ≤ w.toNat at destFits
  change off.toNat+n.toNat ≤ w.toNat at srcFits
  change ∀ i, i < a.toNat → f i = 0 at zero
  change ∀ j, j < n.toNat → f (a.toNat+j) = m.getD (s.toNat+(off.toNat+j)) 0 at copy
  change ∀ i, a.toNat+n.toNat ≤ i → i < w.toNat → f i = 0 at tail
  change s.toNat+64 ≤ d.toNat at before
  change d.toNat+w.toNat ≤ m.size at room
  change d.toNat+w.toNat ≤ 2^32 at word
  have src : (s+off).toNat = s.toNat+off.toNat := addr _ _ (by omega)
  obtain ⟨mid,run1,h1⟩ := zeroLoop (d:=d) (bound:=a) (by omega) (by omega) (by omega) fuel m 0
    (empty m d.toNat f) (by simp) (fun i _ h => zero i h) (by simp only [UInt32.toNat_zero,Nat.sub_zero]; omega)
  obtain ⟨last,j,run2,pos,h2⟩ := copyLoop (source:=s+off) (d:=d) (n:=n) (start:=a.toNat)
    (by omega) (by omega) (by omega) (by omega)
    (fun i h => by rw [src,Nat.add_assoc]; exact copy i h) fuel mid a 0 h1 (by simp) (by simp)
    (by simp only [UInt32.toNat_zero,Nat.sub_zero]; omega)
  obtain ⟨out,run3,h3⟩ := zeroLoop (bound:=w) room word width fuel last j h2 (by omega)
    (fun i h hi => tail i (by omega) hi) (by omega)
  rw [←sameZero] at run3
  refine ⟨out,?_,h3.size,h3.read⟩
  unfold cnf_store_shift
  simp only [decide_eq_true_eq]
  change (do
    let (mem,i) ← cnf_store_shift.loop1 m a d 0 fuel
    let (mem,i,_) ← cnf_store_shift.loop2 mem n (s+off) d i 0 fuel
    let (mem,_) ← cnf_store_shift.loop3 mem w d i fuel
    pure ((),mem)) = _
  rw [run1]; simp only [Option.bind_some,bind]
  rw [run2]; simp only [Option.bind_some]
  rw [run3]; rfl


-- Both existing Bits-producing loops fill exactly the same 64-lane carrier.
private def fill (value : UInt32 → UInt32) (w : UInt32) (a : Bits) (i : UInt32) :
    Nat → Option (Bits × UInt32)
  | 0 => none
  | fuel+1 => if i < w then fill value w ⟨a.at_.setIfInBounds i.toNat (value i)⟩ (i+1) fuel else some (a,i)

private theorem fill_spec (value : UInt32 → UInt32) (f : Nat → UInt32) (w : UInt32)
    (small : w.toNat ≤ 64) (values : ∀ j, j.toNat < w.toNat → value j = f j.toNat)
    (fuel : Nat) (a : Bits) (i : UInt32)
    (h : Prefix (default : Bits).at_ a.at_ 0 f i.toNat) (idx : i.toNat ≤ w.toNat)
    (enough : w.toNat-i.toNat < fuel) :
    ∃ b, fill value w a i fuel = some (b,w) ∧ ∀ j, j < w.toNat → b.at_.getD j 0 = f j := by
  induction fuel generalizing a i with
  | zero => omega
  | succ fuel ih =>
    by_cases step : i<w
    · have lt := UInt32.lt_iff_toNat_lt.mp step
      have next := inc i (by omega)
      have room : 0+i.toNat < (default : Bits).at_.size := by change 0+i.toNat < 64; omega
      have new := write h room
      rw [Nat.zero_add, ←values i lt, ←next] at new
      obtain ⟨b,run,read⟩ := ih ⟨a.at_.setIfInBounds i.toNat (value i)⟩ (i+1) new (by omega) (by omega)
      exact ⟨b,by simpa only [fill,if_pos step] using run,read⟩
    · have eq : i=w := UInt32.toNat_inj.mp (by rw [UInt32.lt_iff_toNat_lt] at step; omega)
      subst i
      refine ⟨a, by simp [fill], ?_⟩
      intro j hj
      have test : 0 ≤ j ∧ j < 0 + w.toNat := by omega
      simpa only [if_pos test,Nat.sub_zero] using h.read j

private def loadValue (l : Layout) (m : Array UInt32) (lhs sw : UInt32) (i : UInt32) : UInt32 :=
  if i < sw then m.getD (rowBase l lhs + i).toNat 0 else 0

private theorem loadFill (l : Layout) (m : Array UInt32) (lhs sw w : UInt32) (a : Bits) (i : UInt32) (fuel : Nat) :
    load_bits.loop1 l m lhs sw w a i fuel = fill (loadValue l m lhs sw) w a i fuel := by
  induction fuel generalizing a i with
  | zero => rfl
  | succ fuel ih => by_cases h : i<w <;> simp only [load_bits.loop1, fill, h, decide_true, decide_false,
      if_true,if_false, Bool.false_eq_true,ih, loadValue,BDD_FALSE,decide_eq_true_eq,rowBase] <;> rfl

private def shiftValue (a : Bits) (k : UInt32) (left : Bool) (w i : UInt32) : UInt32 :=
  if left then if k ≤ i then a.at_.getD (i-k).toNat 0 else 0
  else if i+k < w then a.at_.getD (i+k).toNat 0 else 0

private theorem shiftFill (a : Bits) (k : UInt32) (left : Bool) (w : UInt32) (b : Bits) (i : UInt32) (fuel : Nat) :
    shift_const.loop1 a k left w b i fuel = fill (fun i => shiftValue a k left w i) w b i fuel := by
  induction fuel generalizing b i with
  | zero => rfl
  | succ fuel ih => by_cases h : i<w <;> simp only [shift_const.loop1, fill,h,decide_true,decide_false,
      if_true,if_false,Bool.false_eq_true,ih,shiftValue,BDD_FALSE,decide_eq_true_eq] <;> rfl

private theorem oldStore (l : Layout) (m : Array UInt32) (t w : UInt32) (b : Bits) (f : Nat → UInt32)
    (values : ∀ j, j < w.toNat → b.at_.getD j 0 = f j)
    (room : (rowBase l t).toNat+w.toNat ≤ m.size) (word : (rowBase l t).toNat+w.toNat ≤ 2^32)
    (small : w.toNat ≤ 64) (fuel : Nat) (a : Array UInt32) (i : UInt32)
    (h : Prefix m a (rowBase l t).toNat f i.toNat) (idx : i.toNat ≤ w.toNat) (enough : w.toNat-i.toNat < fuel) :
    ∃ out, store_bits.loop1 l a t b w i fuel = some (out,w) ∧ Prefix m out (rowBase l t).toNat f w.toNat := by
  induction fuel generalizing a i with
  | zero => omega
  | succ fuel ih =>
    by_cases step : i<w
    · have lt := UInt32.lt_iff_toNat_lt.mp step
      have next := inc i (by omega)
      have new := write h (by omega)
      rw [←values i.toNat lt, ←addr (rowBase l t) i (by omega), ←next] at new
      obtain ⟨out,run,done_⟩ := ih _ (i+1) new (by omega) (by omega)
      exact ⟨out,by simpa [store_bits.loop1,step,rowBase] using run,done_⟩
    · have eq : i=w := UInt32.toNat_inj.mp (by rw [UInt32.lt_iff_toNat_lt] at step; omega)
      subst i; exact ⟨a, by simp [store_bits.loop1], h⟩


/-- Full observational equivalence to the extracted load, shift and store
pipeline, including inactive lanes, other term rows, and solver state. -/
theorem materialized (l : Layout) (m : Array UInt32) (t lhs sw w k : UInt32) (left : Bool) (fuel : Nat)
    (width : w.toNat ≤ 64) (count : k.toNat < w.toNat) (enough : w.toNat < fuel)
    (before : (rowBase l lhs).toNat+64 ≤ (rowBase l t).toNat)
    (room : (rowBase l t).toNat+w.toNat ≤ m.size) (word : (rowBase l t).toNat+w.toNat ≤ 2^32) :
    cnf_store_shift l m t lhs sw w k left fuel = (do
      let (input, mem) ← load_bits l m lhs sw w fuel
      let shifted ← shift_const input k left w fuel
      store_bits l mem t shifted w fuel) := by
  let read := fun j => m.getD ((rowBase l lhs).toNat+j) 0
  let f := lane read sw.toNat w.toNat k.toNat left
  let adapted := fun j => if j < sw.toNat then read j else 0
  have start : w.toNat-(0:UInt32).toNat < fuel := by simpa using enough
  have load : ∀ i : UInt32, i.toNat < w.toNat → loadValue l m lhs sw i = adapted i.toNat := by
    intro i hi
    unfold loadValue adapted
    simp only [UInt32.lt_iff_toNat_lt, addr (rowBase l lhs) i (by omega),read]
  obtain ⟨inp,oldL,lanes⟩ := fill_spec (loadValue l m lhs sw) adapted w width load fuel default 0
    (empty _ 0 _) (by simp) start
  have runL : load_bits l m lhs sw w fuel = some (inp,m) := by
    simp only [load_bits,loadFill,oldL,bind,Option.bind_some,Option.pure_def]
  have shifts : ∀ i : UInt32, i.toNat < w.toNat → shiftValue inp k left w i = f i.toNat := by
    intro i hi
    have plus := addr i k (by omega)
    cases left
    · simp only [shiftValue,f,lane,Bool.false_eq_true,if_false,UInt32.lt_iff_toNat_lt,plus]
      by_cases h : i.toNat+k.toNat < w.toNat
      · rw [if_pos h,if_pos h,lanes _ h]
      · rw [if_neg h,if_neg h]
    · simp only [shiftValue,f,lane,if_true]
      by_cases h : k ≤ i
      · rw [if_pos h,if_pos (UInt32.le_iff_toNat_le.mp h),UInt32.toNat_sub_of_le _ _ h,lanes _ (by omega)]
      · rw [if_neg h,if_neg (fun bad => h (UInt32.le_iff_toNat_le.mpr bad))]
  obtain ⟨shifted,oldS,sbits⟩ := fill_spec (fun i => shiftValue inp k left w i) f w width shifts fuel default 0
    (empty _ 0 _) (by simp) start
  have runS : shift_const inp k left w fuel = some shifted := by
    simp only [shift_const,shiftFill,oldS,bind,Option.bind_some,Option.pure_def]
  obtain ⟨orig,oldW,wrote⟩ := oldStore l m t w shifted f sbits room word width fuel m 0
    (empty m _ _) (by simp) start
  obtain ⟨out,run,size,content⟩ := publish l m t lhs sw w k left fuel width count enough before room word
  have same : out = orig := by
    apply Array.ext (size.trans wrote.size.symm)
    intro q h₁ h₂
    have eq := (content q).trans (wrote.read q).symm
    rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h₁, Array.getElem?_eq_getElem h₂] at eq
    exact eq
  rw [run,runL]
  simp only [bind, Option.bind_some]
  rw [runS]; simp only [Option.bind_some]
  rw [store_bits,oldW,same]; rfl

private theorem load_same (l : Layout) (m : Array UInt32) (t sw w : UInt32) (fuel : Nat)
    (width : w.toNat ≤ 64) (enough : w.toNat < fuel) :
    ∃ a, load_bits l m t sw w fuel = some (a,m) := by
  let value := loadValue l m t sw
  let f := fun j : Nat => value j.toUInt32
  have vals : ∀ i : UInt32, i.toNat < w.toNat → value i = f i.toNat := by
    intro i _; simp [f]
  obtain ⟨b,run,_⟩ := fill_spec value f w width vals fuel default 0 (empty _ 0 _) (by simp) (by simpa)
  refine ⟨b,?_⟩
  simp only [load_bits,loadFill,show loadValue l m t sw = value from rfl,run,bind,Option.bind_some,Option.pure_def]

/-- The old binary dispatch also materializes the constant right operand,
whose lanes are unused after decoding the count. That read leaves the arena
unchanged, so the complete two-operand path has the same result. -/
theorem both_operands (l : Layout) (m : Array UInt32) (t lhs rhs sw rw w k : UInt32) (left : Bool) (fuel : Nat)
    (width : w.toNat ≤ 64) (count : k.toNat < w.toNat) (enough : w.toNat < fuel)
    (before : (rowBase l lhs).toNat+64 ≤ (rowBase l t).toNat)
    (room : (rowBase l t).toNat+w.toNat ≤ m.size) (word : (rowBase l t).toNat+w.toNat ≤ 2^32) :
    cnf_store_shift l m t lhs sw w k left fuel = (do
      let (input, mem) ← load_bits l m lhs sw w fuel
      let (_, mem) ← load_bits l mem rhs rw w fuel
      let shifted ← shift_const input k left w fuel
      store_bits l mem t shifted w fuel) := by
  rw [materialized l m t lhs sw w k left fuel width count enough before room word]
  obtain ⟨a,al⟩ := load_same l m lhs sw w fuel width enough
  obtain ⟨b,bl⟩ := load_same l m rhs rw w fuel width enough
  simp only [al,bl,bind,Option.bind_some]

/-- The production count uses the concatenated high and low words and is
strictly narrower than the positive destination width. -/
theorem count_mod (p : Array UInt32) (rhs w : UInt32) (fuel : Nat) (pos : 0 < w.toNat) :
    ∃ k, const_count p rhs w fuel = some k ∧ k.toNat < w.toNat ∧
      k.toNat =
        let at_ := HEADER_WORDS + p.getD 1 0 * LEAF_WORDS + rhs * TERM_WORDS
        let hi := p.getD (at_+7).toNat 0
        let lo := p.getD (at_+6).toNat 0
        ((hi.toUInt64 <<< 32) ||| lo.toUInt64).toNat % w.toNat := by
  let at_ := HEADER_WORDS+p.getD 1 0*LEAF_WORDS+rhs*TERM_WORDS
  let hi := p.getD (at_+7).toNat 0
  let lo := p.getD (at_+6).toNat 0
  let v := (hi.toUInt64 <<< 32) ||| lo.toUInt64
  have less := Nat.mod_lt v.toNat pos
  have n : (v%w.toUInt64).toUInt32.toNat = v.toNat%w.toNat := by
    rw [UInt64.toNat_toUInt32, UInt64.toNat_mod, UInt32.toNat_toUInt64, Nat.mod_eq_of_lt]
    have := w.toNat_lt
    omega
  exact ⟨_,rfl,n ▸ less,n⟩


/-- The source admission checks dependency order and reserves a full 64-word
row per term. They imply the physical ordering and no-wrap conditions. -/
theorem from_table (l : Layout) (n t lhs w : UInt32) (m : Array UInt32)
    (table : l.bits_at.toNat + n.toNat * 64 ≤ l.selects_at.toNat)
    (fits : l.selects_at.toNat ≤ m.size) (earlier : lhs < t) (live : t < n)
    (width : w.toNat ≤ 64) :
    (rowBase l lhs).toNat+64 ≤ (rowBase l t).toNat ∧
    (rowBase l t).toNat+w.toNat ≤ m.size ∧ (rowBase l t).toNat+w.toNat ≤ 2^32 := by
  have top := l.selects_at.toNat_lt
  have loc (q : UInt32) (h : q.toNat < n.toNat) :
      (rowBase l q).toNat = l.bits_at.toNat+q.toNat*64 := by
    have bound : q.toNat*64 < 2^32 := by omega
    have stride : (q*64).toNat=q.toNat*64 := by
      rw [UInt32.toNat_mul]; exact Nat.mod_eq_of_lt bound
    exact (addr _ _ (by rw [stride]; omega)).trans (by rw [stride])
  have lt := UInt32.lt_iff_toNat_lt.mp live
  have prev := UInt32.lt_iff_toNat_lt.mp earlier
  rw [loc lhs (by omega),loc t lt]
  omega


/-- Composition at a constructed clause arena with a packed, full-word
constant count. The caller supplies the admitted row order, positive active
width and the allocated arena size. All copy and word-address bounds follow. -/
theorem constructed (cap rows capacity u : UInt32) (l : Layout) (m p : Array UInt32)
    (t lhs rhs sw rw w : UInt32) (left : Bool) (fuel : Nat)
    (pow : next_pow2 (cap*2) fuel = some u) (made : layout_for_clauses cap rows capacity fuel = some l)
    (budget : Oak.CNFLayout.footprint cap rows capacity u < 2^32) (arena : l.total.toNat ≤ m.size)
    (earlier : lhs < t) (live : t < rows) (pos : 0 < w.toNat) (width : w.toNat ≤ 64) (enough : w.toNat < fuel) :
    ∃ k, const_count p rhs w fuel = some k ∧ cnf_store_shift l m t lhs sw w k left fuel = (do
      let (input, mem) ← load_bits l m lhs sw w fuel
      let (_, mem) ← load_bits l mem rhs rw w fuel
      let shifted ← shift_const input k left w fuel
      store_bits l mem t shifted w fuel) := by
  obtain ⟨_,_,_,_,_,_,bits,sel,state,end_,_⟩ := Oak.CNFLayout.complete_regions cap rows capacity u fuel l pow made budget
  obtain ⟨before,room,word⟩ := from_table l rows t lhs w m (by omega) (by omega) earlier live width
  obtain ⟨k,decoded,count,_⟩ := count_mod p rhs w fuel pos
  exact ⟨k,decoded,both_operands l m t lhs rhs sw rw w k left fuel width count enough before room word⟩

end Oak.CNFShift
