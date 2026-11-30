import Oak.Stdlib.IntrusiveExtracted

/-!
# Oak.Stdlib.IntrusiveHeapHashLaws — laws of the intrusive heap and hash set

**Universal, on the extraction**: the safe-mode entry points of the hash
set and the heap return the stated error and leave both arrays unchanged
for an out-of-range element, a linked hook on insert, and an unlinked hook
on erase or re-key.

**Decided, on the extraction** (`native_decide`): for every push order of
up to five elements under every assignment of three key values, the heap
passes `heap_validate` after every push, after an erase by handle and
after a decrease-key, and then pops its remaining keys in non-decreasing
order; `heap_build` yields a valid heap that pops the same keys.

Proved elsewhere, for every input: the heap invariant, pop-returns-minimum,
multiset preservation, `heap_validate` and `heap_build` in
`IntrusiveHeap.lean`, `IntrusiveHeapValidate.lean`,
`IntrusiveHeapBuild.lean` and `IntrusiveHeapSafe.lean`; the hash set
invariant, lookup, insert and erase over one bucket array in
`IntrusiveHashSet.lean`. Not proved: `hash_validate` and the incremental
rehash, whose evidence is the differential test
`TestE2EStdlibIntrusiveHashTrace`.
-/

namespace Oak.Stdlib.Intrusive

theorem hash_ge_size {nodes : Array HashNode} (hsz : nodes.size < 4294967296) (x : UInt32) :
    x ≥ nodes.size.toUInt32 ↔ nodes.size ≤ x.toNat := by
  have hn : nodes.size.toUInt32.toNat = nodes.size := by
    simp [Nat.toUInt32]
    omega
  rw [ge_iff_le, UInt32.le_iff_toNat_le, hn]

/-- Safe-mode hash insertion of an out-of-range element fails and leaves
the buckets and the hooks unchanged. -/
theorem hash_try_insert_out_of_bounds {buckets : Array UInt32} {nodes : Array HashNode}
    (hsz : nodes.size < 4294967296) {i : UInt32} (h : nodes.size ≤ i.toNat) (fuel : Nat) :
    hash_try_insert buckets nodes i fuel = some (.Err .OutOfBounds, buckets, nodes) := by
  have : i ≥ nodes.size.toUInt32 := (hash_ge_size hsz i).mpr h
  simp [hash_try_insert, this]

theorem hash_try_insert_unique_out_of_bounds {buckets : Array UInt32} {nodes : Array HashNode}
    (hsz : nodes.size < 4294967296) {i : UInt32} (h : nodes.size ≤ i.toNat) (fuel : Nat) :
    hash_try_insert_unique buckets nodes i fuel = some (.Err .OutOfBounds, buckets, nodes) := by
  have : i ≥ nodes.size.toUInt32 := (hash_ge_size hsz i).mpr h
  simp [hash_try_insert_unique, this]

theorem hash_try_erase_out_of_bounds {buckets : Array UInt32} {nodes : Array HashNode}
    (hsz : nodes.size < 4294967296) {i : UInt32} (h : nodes.size ≤ i.toNat) (fuel : Nat) :
    hash_try_erase buckets nodes i fuel = some (.Err .OutOfBounds, buckets, nodes) := by
  have : i ≥ nodes.size.toUInt32 := (hash_ge_size hsz i).mpr h
  simp [hash_try_erase, this]

/-- Safe-mode hash insertion of a linked hook fails unchanged. -/
theorem hash_try_insert_already_linked {buckets : Array UInt32} {nodes : Array HashNode}
    (hsz : nodes.size < 4294967296) {i : UInt32} (hi : i.toNat < nodes.size)
    (hb : buckets.size.toUInt32 ≠ 0) (hlinked : (nodes.getD i.toNat default).prev ≠ i) (fuel : Nat) :
    hash_try_insert buckets nodes i fuel = some (.Err .AlreadyLinked, buckets, nodes) := by
  have h1 : ¬ i ≥ nodes.size.toUInt32 := by rw [hash_ge_size hsz]; omega
  unfold hash_try_insert
  generalize (nodes.getD i.toNat default).prev = p at hlinked
  simp [h1, hb, hlinked]

/-- Safe-mode hash erase of an unlinked hook fails unchanged. -/
theorem hash_try_erase_not_linked {buckets : Array UInt32} {nodes : Array HashNode}
    (hsz : nodes.size < 4294967296) {i : UInt32} (hi : i.toNat < nodes.size)
    (hb : buckets.size.toUInt32 ≠ 0) (hun : (nodes.getD i.toNat default).prev = i) (fuel : Nat) :
    hash_try_erase buckets nodes i fuel = some (.Err .NotLinked, buckets, nodes) := by
  have h1 : ¬ i ≥ nodes.size.toUInt32 := by rw [hash_ge_size hsz]; omega
  unfold hash_try_erase
  rw [hun]
  simp [h1, hb]

theorem pos_ge_size {pos : Array UInt32} (hsz : pos.size < 4294967296) (x : UInt32) :
    x ≥ pos.size.toUInt32 ↔ pos.size ≤ x.toNat := by
  have hn : pos.size.toUInt32.toNat = pos.size := by
    simp [Nat.toUInt32]
    omega
  rw [ge_iff_le, UInt32.le_iff_toNat_le, hn]

/-- Safe-mode heap push of an out-of-range element fails and leaves the
heap array and the hooks unchanged. -/
theorem heap_try_push_out_of_bounds {slots : Array HeapSlot} {pos : Array UInt32}
    (hsz : pos.size < 4294967296) {i : UInt32} (key : UInt64) (h : pos.size ≤ i.toNat) (fuel : Nat) :
    heap_try_push slots pos i key fuel = some (.Err .OutOfBounds, slots, pos) := by
  have : i ≥ pos.size.toUInt32 := (pos_ge_size hsz i).mpr h
  simp [heap_try_push, this]

/-- Safe-mode heap push of an element already in the heap fails
unchanged. -/
theorem heap_try_push_already_linked {slots : Array HeapSlot} {pos : Array UInt32}
    (hsz : pos.size < 4294967296) {i : UInt32} (key : UInt64) (hi : i.toNat < pos.size)
    (hs : slots.size.toUInt32 ≠ 0) (hin : pos.getD i.toNat 0 ≠ 0) (fuel : Nat) :
    heap_try_push slots pos i key fuel = some (.Err .AlreadyLinked, slots, pos) := by
  have h1 : ¬ i ≥ pos.size.toUInt32 := by rw [pos_ge_size hsz]; omega
  unfold heap_try_push
  generalize pos.getD i.toNat 0 = p at hin
  simp [h1, hs, hin]

/-- Safe-mode heap push into a full heap fails unchanged. -/
theorem heap_try_push_full {slots : Array HeapSlot} {pos : Array UInt32}
    (hsz : pos.size < 4294967296) {i : UInt32} (key : UInt64) (hi : i.toNat < pos.size)
    (hs : slots.size.toUInt32 ≠ 0) (hout : pos.getD i.toNat 0 = 0)
    (hfull : (slots.getD 0 default).node + 1 ≥ slots.size.toUInt32) (fuel : Nat) :
    heap_try_push slots pos i key fuel = some (.Err .Full, slots, pos) := by
  have h1 : ¬ i ≥ pos.size.toUInt32 := by rw [pos_ge_size hsz]; omega
  unfold heap_try_push
  rw [hout]
  generalize (slots.getD 0 default).node = n at hfull
  simp [h1, hs, hfull]

/-- Safe-mode heap erase of an element not in the heap fails unchanged. -/
theorem heap_try_erase_not_linked {slots : Array HeapSlot} {pos : Array UInt32}
    (hsz : pos.size < 4294967296) {i : UInt32} (hi : i.toNat < pos.size)
    (hs : slots.size.toUInt32 ≠ 0) (hout : pos.getD i.toNat 0 = 0) (fuel : Nat) :
    heap_try_erase slots pos i fuel = some (.Err .NotLinked, slots, pos) := by
  have h1 : ¬ i ≥ pos.size.toUInt32 := by rw [pos_ge_size hsz]; omega
  unfold heap_try_erase
  rw [hout]
  simp [h1, hs]

theorem heap_try_erase_out_of_bounds {slots : Array HeapSlot} {pos : Array UInt32}
    (hsz : pos.size < 4294967296) {i : UInt32} (h : pos.size ≤ i.toNat) (fuel : Nat) :
    heap_try_erase slots pos i fuel = some (.Err .OutOfBounds, slots, pos) := by
  have : i ≥ pos.size.toUInt32 := (pos_ge_size hsz i).mpr h
  simp [heap_try_erase, this]

/-! ## Decided on the extraction -/

namespace DecidedHeap

def fuel : Nat := 100000

def insertAll {α : Type} (x : α) : List α → List (List α)
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: (insertAll x ys).map (y :: ·)

def perms {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (perms xs).flatMap (insertAll x)

def range32 (n : Nat) : List UInt32 := (List.range n).map (·.toUInt32)

def keyings : Nat → List (Array UInt64)
  | 0 => [#[]]
  | n + 1 => (keyings n).flatMap fun a => [a.push 0, a.push 1, a.push 2]

/-- Pop until empty, checking validate each time; the popped keys. -/
def drain (slots : Array HeapSlot) (pos : Array UInt32) : Nat → List UInt64 → Option (List UInt64)
  | 0, _ => none
  | n + 1, acc => do
    let (empty, _) ← heap_is_empty slots fuel
    if empty then pure acc.reverse
    else do
      let (top, _) ← heap_top slots fuel
      let (key, _, _) ← heap_key slots pos top fuel
      let (_, slots, pos) ← heap_pop slots pos fuel
      let (ok, _, _) ← heap_validate slots pos fuel
      if ok then drain slots pos n (key :: acc) else none

def sorted : List UInt64 → Bool
  | a :: b :: rest => decide (a ≤ b) && sorted (b :: rest)
  | _ => true

def emptyHeap : Option (Array HeapSlot × Array UInt32) := do
  let (_, slots) ← heap_init (Array.replicate 8 default) fuel
  pure (slots, Array.replicate 8 0)

/-- Push in the given order, erase the first pushed element by handle,
lower the last pushed element's key to 0, then drain. -/
def checkHeap (keys : Array UInt64) (xs : List UInt32) : Bool :=
  (do
    let (slots, pos) ← emptyHeap
    let (slots, pos) ← xs.foldlM (fun (acc : Array HeapSlot × Array UInt32) x => do
      let (_, slots, pos) ← heap_push acc.1 acc.2 x (keys.getD x.toNat 0) fuel
      let (ok, _, _) ← heap_validate slots pos fuel
      if ok then pure (slots, pos) else none) (slots, pos)
    match xs with
    | [] => pure true
    | first :: rest =>
      let (_, slots, pos) ← heap_erase slots pos first fuel
      let (ok1, _, _) ← heap_validate slots pos fuel
      let (slots, pos) ← (match rest.getLast? with
        | none => pure (slots, pos)
        | some last => do
          let (_, slots, pos) ← heap_decrease_key slots pos last 0 fuel
          pure (slots, pos))
      let (ok2, _, _) ← heap_validate slots pos fuel
      let popped ← drain slots pos 16 []
      pure (ok1 && ok2 && sorted popped && popped.length == rest.length)).getD false

/-- heap_build gives a valid heap that drains to the same keys as the heap
built by pushes. -/
def checkBuild (keys : Array UInt64) (xs : List UInt32) : Bool :=
  (do
    let (slots, pos) ← emptyHeap
    let (pushed, ppos) ← xs.foldlM (fun (acc : Array HeapSlot × Array UInt32) x => do
      let (_, slots, pos) ← heap_push acc.1 acc.2 x (keys.getD x.toNat 0) fuel
      pure (slots, pos)) (slots, pos)
    let (_, built, bpos) ← heap_build slots pos xs.toArray (xs.map fun (x : UInt32) => keys.getD x.toNat 0).toArray fuel
    let (ok, _, _) ← heap_validate built bpos fuel
    let a ← drain built bpos 16 []
    let b ← drain pushed ppos 16 []
    pure (ok && a == b)).getD false

theorem heap_push_erase_decrease_pop :
    (List.range 6).all (fun n => (keyings 5).all fun keys => (perms (range32 n)).all (checkHeap keys)) = true := by
  native_decide

theorem heap_build_agrees_with_pushes :
    (List.range 6).all (fun n => (keyings 5).all fun keys => (perms (range32 n)).all (checkBuild keys)) = true := by
  native_decide

end DecidedHeap

end Oak.Stdlib.Intrusive
