import Oak.BDDUniqueARM64Exhaust

/-! A sequence of little-endian W stores in the interner's arena. This
relates byte addresses to the source array and frames reads in the caller's
separate layout descriptor and stack. -/
set_option autoImplicit false
namespace Oak.BDDUnique.ARM64Publication
open Oak.AArch64SpillMemory (Memory storeBytes loadBytes)
open Oak.LRATHeaderMemory (Represents read32)
open Oak.CNFEmission (Layout)

abbrev Writes := List (UInt32 × UInt32)
def bounded (ws : Writes) (len : Nat) := ∀ w ∈ ws, w.1.toNat<len
def storeAt (m : Memory) (ptr : Nat) (i v : UInt32) :=
  storeBytes 4 m (ptr+i.toNat*4) (v.toBitVec.zeroExtend 64)
def bytes (ptr : Nat) (m : Memory) : Writes → Memory
  | [] => m
  | (i,v)::ws => bytes ptr (storeAt m ptr i v) ws
def words (a : Array UInt32) : Writes → Array UInt32
  | [] => a
  | (i,v)::ws => words (a.setIfInBounds i.toNat v) ws

theorem read_after_store (m : Memory) (addr : Nat) (v : UInt32) :
    read32 (storeBytes 4 m addr (v.toBitVec.zeroExtend 64)) addr=v.toBitVec := by
  have h := Oak.AArch64SpillMemory.load_store .w32 m addr (v.toBitVec.zeroExtend 64)
  have short := congrArg (fun (word : BitVec 64) => word.extractLsb' 0 32) h
  simpa [read32,Oak.AArch64SpillMemory.Kind.bytes,Oak.AArch64SpillMemory.normalize,
    BitVec.extractLsb'_setWidth_of_le (by decide : 0+32≤64)] using short

theorem represents_one {m ptr a i} (v : UInt32) (ok : i.toNat<a.size) (p : Represents m ptr a) :
    Represents (storeAt m ptr i v) ptr (a.setIfInBounds i.toNat v) := by
  intro j hj
  simp only [Array.size_setIfInBounds] at hj
  simp only [Array.getD_eq_getD_getElem?,Array.getElem?_setIfInBounds]
  by_cases same : i.toNat=j
  · subst j
    simp [ok]
    exact read_after_store m _ v
  · simp [same]
    unfold read32 storeAt
    rw [Oak.AArch64SpillMemory.load_disjoint _ _ _ _ _ _ (by omega)]
    simpa only [Array.getD_eq_getD_getElem?,read32] using p j hj

theorem represents {m ptr a} (p : Represents m ptr a) (ws : Writes) (ok : bounded ws a.size) :
    Represents (bytes ptr m ws) ptr (words a ws) := by
  induction ws generalizing m a with
  | nil => exact p
  | cons w rest ih =>
    apply ih (represents_one w.2 (ok w (.head _)) p)
    intro x hx
    simpa only [Array.size_setIfInBounds] using ok x (.tail _ hx)

theorem load_outside (m : Memory) (ptr len addr n : Nat) (ws : Writes) (ok : bounded ws len)
    (apart : addr+n≤ptr ∨ ptr+len*4≤addr) : loadBytes n (bytes ptr m ws) addr=loadBytes n m addr := by
  induction ws generalizing m with
  | nil => rfl
  | cons w rest ih =>
    rw [bytes,ih _ (fun x hx => ok x (.tail _ hx))]
    exact Oak.AArch64SpillMemory.load_disjoint _ _ _ _ _ _ (by have := ok w (.head _); omega)

theorem byte_outside (m : Memory) (ptr addr : Nat) (ws : Writes)
    (apart : ∀ w ∈ ws, addr<ptr+w.1.toNat*4 ∨ ptr+w.1.toNat*4+4≤addr) :
    bytes ptr m ws addr=m addr := by
  induction ws generalizing m with
  | nil => rfl
  | cons w rest ih =>
    rw [bytes,ih _ (fun x hx => apart x (.tail _ hx))]
    exact Oak.AArch64SpillMemory.store_outside _ _ _ _ _ (apart w (.head _))

/-- Source order matters: node fields first, then the packed bucket, then count. -/
def insertion (l : Layout) (n h v lo hi hash : UInt32) : Writes :=
  [(l.var_at+n,v),(l.low_at+n,lo),(l.high_at+n,hi),
   (l.unique_at+h,packed l.umask hash n),(l.state_at,n+1)]

theorem insertion_bounded {l n h} {a : Array UInt32} (g : Geometry l) (space : l.total.toNat≤a.size)
    (room : n<l.cap) (slot : h≤l.umask) (v lo hi hash : UInt32) :
    bounded (insertion l n h v lo hi hash) a.size := by
  intro w member
  have bound (c : Cell) (valid : c.valid l) := Nat.lt_of_lt_of_le (g.cells c valid) space
  simp only [insertion,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with eq|eq|eq|eq|eq <;> subst w
  · exact bound (.var n) room
  · exact bound (.low n) room
  · exact bound (.high n) room
  · exact bound (.slot h) slot
  · simpa [Cell.addr,Oak.CNFEmission.STATE_COUNT] using bound .count trivial

theorem insertion_words (l : Layout) (a : Array UInt32) (n h v lo hi hash : UInt32) :
    words a (insertion l n h v lo hi hash) = insertWords l a n h v lo hi (packed l.umask hash n) := by
  simp [insertion,words,insertWords,store,Cell.addr,Oak.CNFEmission.STATE_COUNT]

end Oak.BDDUnique.ARM64Publication
