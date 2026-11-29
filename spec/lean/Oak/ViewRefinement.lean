/-! # Compiler correspondence for view and span access

`docs/spec/50-borrowing.md` gives a view `[]T` (and a span `[*]T`) one
meaning: a window of `len` elements over an owner, read (and for a span
written) by index, narrowed by `subslice`, with every access bounds-checked
against `len` and a failure trapping (`20-types.md`, `90-backend.md` §2:
never C UB). The Lean extraction (`95-extraction.md` §3) reads `arr[i]` as
`Array.getD` and clamps a window, sound for runs that took no trapping
path. The C backend realizes a view as `{ const T *base; u32 len; }` and
the accesses as the helpers `oak_view_index_T`, `oak_view_subslice_T`,
`oak_span_index_T`, `oak_span_store_T`, `oak_span_subslice_T`
(`codegen/codegen.go`, `emitViewType`/`emitSpanType`):

```c
static inline T oak_view_index_T(oak_view_T v, u64 i) {
  if (i >= (u64)v.len) { __builtin_trap(); }
  return v.base[i];
}
static inline oak_view_T oak_view_subslice_T(oak_view_T v, u64 start, u64 n) {
  if (start > (u64)v.len || n > (u64)v.len - start) { __builtin_trap(); }
  return (oak_view_T){ start == 0 ? v.base : v.base + start, (u32)n };
}
static inline void oak_span_store_T(oak_span_T v, u64 i, T value) {
  if (i >= (u64)v.len) { __builtin_trap(); }
  v.base[i] = value;
}
```

This module states the correspondence the way `Oak.ArithmeticRefinement`
does for arithmetic: the guards are transliterated over an abstract view —
a start offset and a length into a backing array — and proved to be
exactly the bounds conditions the spec states; the accepted read is proved
to land inside the backing array and to agree with the extraction's
`getD`; and `subslice` is proved to keep the window inside its parent. The
`u64` arithmetic in the guards is modeled over `Nat`: the lengths are
`u32` values and the indices `u64` values, so no comparison wraps, and the
one subtraction `(u64)v.len - start` is evaluated only after `start >
(u64)v.len` has been found false, so it never wraps either —
`subslice_guard_iff` is the statement that the two-part C condition is the
single abstract inequality. The emitted helper text is pinned to this
transliteration by `codegen/view_refinement_test.go`.

The correspondence covers the guard logic and index arithmetic. At zero
offset the C helper returns the original base directly, including the null
base of a zero-initialized empty view. For a positive offset it relies on
C pointer arithmetic within the backing object (including the one-past
address for an empty suffix). The model assumes that the borrower supplies
that object as described in `50-borrowing.md`. -/

namespace Oak.ViewRefinement

/-- An abstract view or span: `len` elements starting `start` elements into
    the backing array it was carved from. -/
structure View where
  start : Nat
  len : Nat
  deriving DecidableEq, Repr

/-- The window lies inside a backing array of `size` elements — what
    `view(&owner)` establishes and every helper below preserves. -/
def WellFormed (v : View) (size : Nat) : Prop := v.start + v.len ≤ size

/-! ## Index -/

/-- `if (i >= (u64)v.len) { __builtin_trap(); }`: the access proceeds when
    the guard is false. -/
def indexGuard (v : View) (i : Nat) : Bool := !decide (i ≥ v.len)

theorem index_guard_iff (v : View) (i : Nat) : indexGuard v i = true ↔ i < v.len := by
  unfold indexGuard; simp <;> omega

/-- The element the accepted read touches, as an index into the backing
    array (`v.base[i]` with `base` the `start`th element). -/
def indexAt (v : View) (i : Nat) : Nat := v.start + i

/-- An accepted read stays inside the backing array. -/
theorem index_in_backing (v : View) (size i : Nat) (hw : WellFormed v size) (h : i < v.len) :
    indexAt v i < size := by
  unfold WellFormed at hw; unfold indexAt; omega

/-- The accepted read is the extraction's `getD` at the same index, and the
    default is never taken: `getD` and the checked access agree. -/
theorem index_read_agrees {α : Type} (backing : Array α) (v : View) (i : Nat) (zero : α)
    (hw : WellFormed v backing.size) (h : i < v.len) :
    backing.getD (indexAt v i) zero = backing[indexAt v i]'(index_in_backing v backing.size i hw h) := by
  have hin := index_in_backing v backing.size i hw h
  simp [Array.getD, hin]

/-! ## Store

`oak_span_store_T` has the index helper's guard exactly; a store that passes
it writes inside the backing array, and `setIfInBounds` — the extraction's
write — performs it rather than dropping it. -/

theorem store_in_backing (v : View) (size i : Nat) (hw : WellFormed v size) (h : indexGuard v i = true) :
    indexAt v i < size :=
  index_in_backing v size i hw ((index_guard_iff v i).mp h)

theorem store_agrees {α : Type} (backing : Array α) (v : View) (i : Nat) (value : α)
    (hw : WellFormed v backing.size) (h : i < v.len) :
    (backing.setIfInBounds (indexAt v i) value).size = backing.size ∧
      (backing.setIfInBounds (indexAt v i) value)[indexAt v i]'(by
        rw [Array.size_setIfInBounds]; exact index_in_backing v backing.size i hw h) = value := by
  have hin := index_in_backing v backing.size i hw h
  refine ⟨Array.size_setIfInBounds .., ?_⟩
  simp [Array.setIfInBounds, hin]

/-! ## Subslice -/

/-- `if (start > (u64)v.len || n > (u64)v.len - start) { __builtin_trap(); }`
    — the second operand is evaluated only when the first is false, so the
    subtraction never wraps; over `Nat` the same two-part condition. -/
def subsliceGuard (v : View) (start n : Nat) : Bool :=
  !(decide (start > v.len) || decide (n > v.len - start))

/-- The two-part C guard is the one abstract inequality: the window
    `[start, start + n)` lies inside `[0, len)`. -/
theorem subslice_guard_iff (v : View) (start n : Nat) :
    subsliceGuard v start n = true ↔ start + n ≤ v.len := by
  unfold subsliceGuard; simp <;> omega

/-- The subslice starts at the parent offset plus `start`. The `(u32)n` narrowing is
    exact under the guard, since `n ≤ v.len` and `v.len` is a `u32`. -/
def subslice (v : View) (start n : Nat) : View := { start := v.start + start, len := n }

/-- At offset zero the C helper reuses the original base. -/
theorem subslice_zero_start (v : View) (n : Nat) : (subslice v 0 n).start = v.start := by
  simp [subslice]

/-- An accepted subslice keeps the window inside the backing array. -/
theorem subslice_wellFormed (v : View) (size start n : Nat) (hw : WellFormed v size)
    (hg : start + n ≤ v.len) : WellFormed (subslice v start n) size := by
  unfold WellFormed at *; unfold subslice; simp; omega

/-- An accepted subslice reads exactly the parent's elements it names: index
    `i` of the child is index `start + i` of the parent. -/
theorem subslice_index (v : View) (start n i : Nat) :
    indexAt (subslice v start n) i = indexAt v (start + i) := by
  unfold indexAt subslice; simp; omega

/-- An open upper bound uses the evaluated receiver's length. Its guard
    accepts exactly the corresponding subslice, including the empty end. -/
theorem suffix_guard_iff (v : View) (low : Nat) :
    subsliceGuard v low (v.len - low) = true ↔ low ≤ v.len := by
  rw [subslice_guard_iff]
  omega

/-- Unsigned C narrowing keeps the low 64 bits. Checking the range first
    gives the exact saturation used by the bounds comparisons below. -/
theorem wide_bound_cast (i : Nat) :
    (if i > 2 ^ 64 - 1 then 2 ^ 64 - 1 else i % 2 ^ 64) = min i (2 ^ 64 - 1) := by
  split <;> rename_i h
  · exact (Nat.min_eq_right (by omega)).symm
  · rw [Nat.mod_eq_of_lt (by omega), Nat.min_eq_left (by omega)]

/-- Testing the high word implements the same conversion in the interpreter. -/
theorem wide_bound_words (hi lo : Nat) (hlo : lo < 2 ^ 64) :
    (if hi = 0 then lo else 2 ^ 64 - 1) = min (hi * 2 ^ 64 + lo) (2 ^ 64 - 1) := by
  split <;> rename_i h
  · subst hi
    simp [Nat.min_eq_left (by omega : lo ≤ 2 ^ 64 - 1)]
  · exact (Nat.min_eq_right (by omega)).symm

/-- Saturating a wide index to u64 preserves both the strict element guard
    and the inclusive endpoint guard for every representable u32 length. -/
theorem wide_bound_comparisons (i len : Nat) (hlen : len < 2 ^ 32) :
    ((min i (2 ^ 64 - 1) < len) ↔ i < len) ∧
    ((min i (2 ^ 64 - 1) ≤ len) ↔ i ≤ len) := by
  omega

/-- Clamping both operands preserves the whole low/high slice guard and
    the start/count subslice guard even if both exceed the u64 range. -/
theorem wide_slice_bounds (a b len : Nat) (hlen : len < 2 ^ 32) :
    ((min a (2 ^ 64 - 1) ≤ min b (2 ^ 64 - 1) ∧ min b (2 ^ 64 - 1) ≤ len) ↔
      (a ≤ b ∧ b ≤ len)) ∧
    ((min a (2 ^ 64 - 1) + min b (2 ^ 64 - 1) ≤ len) ↔ a + b ≤ len) := by
  omega

/-- The self-hosted solver uses a 32-bit array selector after checking
    that the original operand fits. The two obligations are equivalent to
    checking the original index against the array length. -/
theorem solver_index_guard (k len : Nat) (hlen : len ≤ 2 ^ 32) :
    k < len ↔ k < 2 ^ 32 ∧ k % 2 ^ 32 < len := by
  constructor
  · intro h
    have fits := Nat.lt_of_lt_of_le h hlen
    exact ⟨fits, by rwa [Nat.mod_eq_of_lt fits]⟩
  · rintro ⟨fits, h⟩
    rwa [Nat.mod_eq_of_lt fits] at h

/-- The narrowing `(u32)n` in the helper is exact: under the guard `n` fits
    the parent's `u32` length. -/
theorem subslice_len_fits (v : View) (start n : Nat) (hg : start + n ≤ v.len) (hlen : v.len < 2 ^ 32) :
    n < 2 ^ 32 := by omega


/-! ## Owned arrays (`[N]T`)

```c
static inline u64 oak_bounds_trap(void) { __builtin_trap(); return 0; }
#define oak_0index(base, len, i) ((base)[oak_lv_idx((u64)(i), (u64)(len))])
static inline u64 oak_lv_idx(u64 i, u64 len) { if (i >= len) { __builtin_trap(); } return i; }
#define oak_store(base, len, i, v) do { (base)[oak_lv_idx((u64)(i), (u64)(len))] = (v); } while (0)
```

An owned array's length is its static `N`. The read macro now uses the
lvalue helper: it traps on `i >= len` and returns the unchanged index
otherwise. `owned_store_guard_iff` identifies that admission with `i < len`,
so reads, lvalues and stores still use the view guard at `start = 0`.

Each read-macro operand occurs once, and so does the store macro's index,
through the same lvalue helper: the store evaluated `i` twice, so an index
that was a call was checked at one position and written at another. An
index the stored value's call could change is evaluated before that call by
the backend's sequencing pass, as left-to-right evaluation requires
(`10-syntax.md` §3d). That syntactic property is pinned
by the emitted-text tests and exercised by effectful-index regressions
(`compiler/e2e_store_order_test.go`). The model below covers the checked numeric result;
it does not formalize C expression evaluation or pointer semantics. -/

/-- `(u64)(i) < (u64)(len)`: the read proceeds. -/
def ownedIndexGuard (len i : Nat) : Bool := decide (i < len)

theorem owned_index_guard_iff (len i : Nat) : ownedIndexGuard len i = true ↔ i < len := by
  unfold ownedIndexGuard; simp

/-- The lvalue and store guards trap on `i >= len`: the same admission. -/
theorem owned_store_guard_iff (len i : Nat) : (!decide (i ≥ len)) = ownedIndexGuard len i := by
  unfold ownedIndexGuard
  by_cases h : i < len
  · have hn : ¬ i ≥ len := Nat.not_le.mpr h
    simp [h, hn]
  · have hge : i ≥ len := Nat.not_lt.mp h
    simp [h, hge]

/-- The numeric result of `oak_lv_idx`: a trap or the original index. -/
def ownedCheckedIndex (len i : Nat) : Option Nat :=
  if i ≥ len then none else some i

theorem owned_checked_index_some_iff (len i result : Nat) :
    ownedCheckedIndex len i = some result ↔ i < len ∧ i = result := by
  unfold ownedCheckedIndex
  by_cases h : i ≥ len
  · simp [h, Nat.not_lt.mpr h]
  · simp [h, Nat.lt_of_not_ge h]

theorem owned_checked_index_none_iff (len i : Nat) :
    ownedCheckedIndex len i = none ↔ i ≥ len := by
  unfold ownedCheckedIndex
  by_cases h : i ≥ len <;> simp [h]

/-- An owned array is the view of itself at offset zero: its guard is the
    view guard. -/
theorem owned_is_view_at_zero (len i : Nat) : ownedIndexGuard len i = indexGuard ⟨0, len⟩ i := by
  rw [← owned_store_guard_iff]; rfl

/-! ## Scalar record casts

Each tag names a refinement on a common scalar carrier. An absent tag
denotes the base type. Quantification over predicates makes the criterion
independent of any particular refinement definition. -/

private def accepts (p : String → Nat → Prop) : Option String → Nat → Prop
  | none, _ => True
  | some name, n => p name n

def ScalarFlow (field target : Option String) : Prop :=
  ∀ (p : String → Nat → Prop) (n : Nat), accepts p field n → accepts p target n

/-- Reading can erase a refinement, or preserve its name. These are all
    the read conversions valid for every interpretation of the names. -/
theorem scalar_read_iff (field target : Option String) :
    ScalarFlow field target ↔ target = none ∨ field = target := by
  constructor
  · intro flow
    cases target with
    | none => exact Or.inl rfl
    | some t =>
      right
      cases field with
      | none => exact False.elim (flow (fun _ _ => False) 0 trivial)
      | some f =>
        exact congrArg some (flow (fun name _ => f = name) 0 rfl)
  · rintro (rfl | rfl)
    · intro _ _ _; trivial
    · intro _ _ h; exact h

/-- Each accepted read and each write back to the underlying record is
    valid for every interpretation exactly when the names agree. -/
theorem scalar_span_iff (field target : Option String) :
    ScalarFlow field target ∧ ScalarFlow target field ↔ field = target := by
  rw [scalar_read_iff, scalar_read_iff]
  constructor
  · rintro ⟨ht | he, hf | he'⟩
    · exact hf.trans ht.symm
    · exact he'.symm
    · exact he
    · exact he
  · rintro rfl
    exact ⟨Or.inr rfl, Or.inr rfl⟩

/-- The source cast rule chooses a base target. All fields can flow to a
    base read, and a read/write view is sound exactly for base fields. -/
theorem scalar_base_cast (field : Option String) :
    ScalarFlow field none ∧ ((ScalarFlow field none ∧ ScalarFlow none field) ↔ field = none) :=
  ⟨(scalar_read_iff field none).2 (Or.inl rfl), scalar_span_iff field none⟩

/-- Flattening each row in declaration order gives exactly the descriptor
    length computed by the C helper, in unbounded arithmetic. -/
theorem scalar_flat_length {R A : Type} (fields : R → List A) (k : Nat)
    (shape : ∀ r, (fields r).length = k) (rows : List R) :
    (rows.flatMap fields).length = rows.length * k := by
  induction rows with
  | nil => simp
  | cons r rs ih =>
    simp only [List.flatMap_cons, List.length_append, shape, ih, List.length_cons,
      Nat.succ_mul, Nat.add_comm k]

/-- The source length guard in generated C and Lean accepts exactly the
    casts whose mathematical result is representable in Oak's u32 length. -/
theorem scalar_flat_fits {R A : Type} (fields : R → List A) (k : Nat)
    (pos : 0 < k) (shape : ∀ r, (fields r).length = k) (rows : List R) :
    rows.length ≤ (2^32 - 1) / k ↔ (rows.flatMap fields).length ≤ 2^32 - 1 := by
  rw [scalar_flat_length fields k shape, Nat.le_div_iff_mul_le pos]

/-- The scalar at a row's base offset plus its lane is that row's own
    lane, for any prefix and suffix of rows and any fixed positive width. -/
theorem scalar_flat_get {R A : Type} (fields : R → List A) (k : Nat)
    (shape : ∀ r, (fields r).length = k) (before after : List R) (row : R)
    (i : Nat) (lane : i < k) :
    ((before ++ row :: after).flatMap fields)[before.length * k + i]? =
      (fields row)[i]? := by
  rw [List.flatMap_append, List.flatMap_cons]
  have offset := scalar_flat_length fields k shape before
  rw [List.getElem?_append_right (by omega), offset, Nat.add_sub_cancel_left]
  exact List.getElem?_append_left (by rw [shape]; exact lane)

/-- A pack of positive length can check the whole range at once. Source
    lane indices wrap modulo the index word, and a view length is smaller
    than that modulus. If a run crosses the end, it reaches the invalid
    index equal to the length before any subsequent index can wrap. -/
theorem pack_bounds_iff (first lanes len modulus : Nat)
    (hfirst : first < modulus) (hlen : len < modulus) (nonempty : 0 < lanes) :
    (∀ i, i < lanes → (first + i) % modulus < len) ↔ first + lanes ≤ len := by
  constructor
  · intro valid
    have atZero := valid 0 nonempty
    simp only [Nat.add_zero, Nat.mod_eq_of_lt hfirst] at atZero
    apply Classical.byContradiction
    intro outside
    have hit : len - first < lanes := by omega
    have bad := valid (len - first) hit
    have next : first + (len - first) = len := by omega
    rw [next, Nat.mod_eq_of_lt hlen] at bad
    omega
  · intro bound i hi
    have inside : first + i < len := by omega
    simpa only [Nat.mod_eq_of_lt (Nat.lt_trans inside hlen)] using inside

end Oak.ViewRefinement
