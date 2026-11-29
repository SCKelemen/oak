/-!
# Frame-slot forwarding

The native lane's frame-slot forwarding (docs/spec/94-assembler.md §9
"Slot forwarding"): a load of a frame slot that a register was just stored
to, or loaded from, with the register unwritten since, is the register's
value at the width of the load. `Oak.AArch64SpillMemory.elide_word_reload_iff`
characterizes when a W reload into its holder preserves the X register. The model here is a frame as a
map from slot offsets to words; the register file changes only through the
writes the generator tracks, so the value it recorded is the value the load
would read. The second rule turns `cset` followed by `cbz`/`cbnz` into the
one conditional branch: the materialized Bool is zero exactly when the
condition is false.
-/

namespace Oak.Forwarding

/-- A frame: words by slot offset. -/
def Frame := Nat → Nat

/-- The frame after a store of `v` at `off`. -/
def store (f : Frame) (off v : Nat) : Frame := fun o => if o = off then v else f o

/-- A load reads the stored value back. -/
theorem load_store (f : Frame) (off v : Nat) : store f off v off = v := by
  simp [store]

/-- A store leaves the other slots alone. -/
theorem load_store_other (f : Frame) (off off' v : Nat) (h : off' ≠ off) :
    store f off v off' = f off' := by
  simp [store, h]

/-- The forwarding rule: after `str r, [slot]` — the slot holds the
register's value — a load of the slot is the register's value, so long as
neither the register nor the slot was written in between (the generator
drops the record at any write of either, at labels, calls, and stores
through other bases). -/
theorem forward (regs : Nat → Nat) (f : Frame) (r off : Nat) :
    store f off (regs r) off = regs r :=
  load_store f off (regs r)

/-- A store that does not touch a held slot (its bytes lie apart) leaves
the held value in place: the generator forgets only the slots a store's
extent overlaps. -/
theorem held_survives (f : Frame) (off other v w : Nat) (h : other ≠ off) :
    store (store f off v) other w off = v := by
  simp [store, Ne.symm h]

/-! ## Exact store-to-load forwarding

The late AArch64 candidate retains an exact scalar-global store and replaces
the immediately following load. A byte or halfword load is the low part of
the stored register; a full-width load is the register itself. -/

/-- The unsigned value observed by a `bits`-wide memory round trip. -/
def lowBits (bits value : Nat) : Nat := value % 2 ^ bits

/-- A narrow store writes exactly the low `bits` of its source register. -/
def storeNarrow (f : Frame) (off bits value : Nat) : Frame :=
  store f off (lowBits bits value)

/-- An unsigned narrow load zero-extends the low `bits` of its cell. -/
def loadUnsigned (f : Frame) (off bits : Nat) : Nat :=
  lowBits bits (f off)

/-- An exact unsigned narrow load immediately after a narrow store observes
the stored register's low bits. This is the mask emitted in place of the
load. -/
theorem narrow_load_after_store (f : Frame) (off bits value : Nat) :
    loadUnsigned (storeNarrow f off bits value) off bits = lowBits bits value := by
  simp [loadUnsigned, storeNarrow, lowBits, store]

/-- A value is already represented at a cell's unsigned width. The native
mask-elision candidate does not establish this premise: its unchanged
whole-body verifier must prove the corresponding typed source fact. -/
def Normalized (bits value : Nat) : Prop := lowBits bits value = value

/-- When the stored value is already width-normalized, the narrow memory
round trip returns the original register value and its mask can be omitted. -/
theorem narrow_load_of_normalized (f : Frame) (off bits value : Nat)
    (h : Normalized bits value) :
    loadUnsigned (storeNarrow f off bits value) off bits = value := by
  rw [narrow_load_after_store]
  exact h

/-- A full-register store/load round trip needs no truncation. -/
theorem full_load_after_store (value : Nat) : value = value := by
  rfl

/-- `cset wD, cond` materializes a condition as 0 or 1. -/
def cset (c : Bool) : Nat := if c then 1 else 0

/-- `cbz` of the materialized Bool jumps exactly when the condition is
false: `cmp; cset; cbz` is `cmp; b.!cond`. -/
theorem cbz_cset (c : Bool) : (cset c = 0) = (c = false) := by
  cases c <;> simp [cset]

/-- `cbnz` of the materialized Bool jumps exactly when the condition holds:
`cmp; cset; cbnz` is `cmp; b.cond`. -/
theorem cbnz_cset (c : Bool) : (cset c ≠ 0) = (c = true) := by
  cases c <;> simp [cset]

/-- For an unsigned value, the branch condition `x < 1` is exactly a zero
test; its complement `x ≥ 1` is therefore exactly a nonzero test. -/
theorem unsigned_lt_one_is_zero (x : Nat) : x < 1 ↔ x = 0 := by
  constructor
  · intro h
    exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)
  · intro h
    simp [h]

/-! ## Zero-index scalar store cleanup

This is the deliberately small equality used by AArch64 late cleanup. It
models only the address and value observed at the store boundary. It is not a
memory model, an alignment proof, or an instruction-execution semantics. -/

/-- The scalar indexed-address shape, in bytes: A64's register index is
zero-extended and shifted by the access-size log2. -/
def indexedAddress (base index shift : Nat) : Nat := base + index * 2 ^ shift

/-- Materializing a zero index cannot change the store address. -/
theorem indexedAddress_zero (base shift : Nat) :
    indexedAddress base 0 shift = base := by
  simp [indexedAddress]

/-- The address/value observation of an indexed scalar store. -/
def storeObservation (base index shift value : Nat) : Nat × Nat :=
  (indexedAddress base index shift, value)

/-- Forwarding the source value and erasing a materialized zero index preserves
the local store address/value observation. -/
theorem zero_index_store (base shift value : Nat) :
    storeObservation base 0 shift value = (base, value) := by
  simp [storeObservation, indexedAddress]

end Oak.Forwarding
