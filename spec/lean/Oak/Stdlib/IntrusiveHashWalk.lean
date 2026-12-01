import Oak.Stdlib.IntrusiveHashSet
import Oak.Stdlib.IntrusiveHeapHashLaws

/-!
# Oak.Stdlib.IntrusiveHashWalk — the hash set walks: validate, count, find-next, safe mode

Universal theorems about the chained hash set of
`stdlib/intrusive_hash.oak`, on the extraction, over the invariant `Table`
of `Oak.Stdlib.IntrusiveHashSet`.

- `flat ch n` is the concatenation of the chains of buckets `0 .. n - 1`.
  On a `Table` it has no repetition (`Table.flat_nodup`), it lists exactly
  the members (`Table.member_flat`), and it is no longer than the hook
  array (`Table.flat_le`, a pigeonhole).
- `hash_count_spec`: `hash_count` changes nothing and returns the length
  of `flat ch buckets.size`, the number of members.
- `hash_find_first`, `hash_find_next_spec`: `hash_find` returns the first
  hook of the bucket's chain that stores the hash and `hash_find_next` the
  first one after hook `i` that stores the hash of `i` (`firstWith`, which
  is `NIL` when there is none; `firstWith_spec`). Starting at `hash_find`
  and following `hash_find_next` therefore visits the hooks of the chain
  with that hash in chain order, each once, and ends in `NIL`.
- `hash_validate_decides`: for arrays whose sizes fit `u32`, with fuel
  above `buckets.size + nodes.size + 3`, `hash_validate` returns, changes
  nothing, and is true exactly when `Table buckets nodes ch` holds for
  some `ch`. Nothing is assumed about the contents of either array.
- `hash_try_insert_table`, `hash_try_insert_unique_table`,
  `hash_try_erase_table`: on a `Table`, for every hook index, the
  safe-mode form returns the stated error with both arrays unchanged, or
  `Ok` with the effect of the normal-mode form.
- `hash_holds_spec`: the membership walk of `hash_try_erase` returns true
  exactly for a hook in a chain of this bucket array. So
  `hash_try_erase_table` covers every hook index: a hook in no chain,
  whatever its links are, gets `Err NotLinked` and nothing changes.
- `try_erase_stale_refused` (evaluated by the kernel): a hook in no chain
  whose `prev` link names a member is refused and both arrays are
  unchanged.
-/

namespace Oak.Stdlib.Intrusive.HashSet

open Oak.Stdlib.Intrusive
open Oak.Stdlib.Intrusive.Heap (upd upd_apply length_le_of_nodup_subset add1)

theorem usz {n : Nat} (h : n < 4294967296) : n.toUInt32.toNat = n := by
  simp [Nat.toUInt32]; omega

/-! ## All chains as one list -/

/-- The chains of buckets `0 .. n - 1`, concatenated. -/
def flat (ch : Nat → List Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => flat ch n ++ ch n

theorem mem_flat {ch : Nat → List Nat} {x : Nat} :
    ∀ {n : Nat}, x ∈ flat ch n ↔ ∃ b, b < n ∧ x ∈ ch b := by
  intro n
  induction n with
  | zero => simp [flat]
  | succ n ih =>
    simp only [flat, List.mem_append, ih]
    constructor
    · rintro (⟨b, hb, hx⟩ | hx)
      · exact ⟨b, by omega, hx⟩
      · exact ⟨n, by omega, hx⟩
    · rintro ⟨b, hb, hx⟩
      by_cases e : b = n
      · right; rw [← e]; exact hx
      · left; exact ⟨b, by omega, hx⟩

theorem flat_length_succ (ch : Nat → List Nat) (n : Nat) :
    (flat ch (n + 1)).length = (flat ch n).length + (ch n).length := by
  simp [flat]

theorem flat_length_mono (ch : Nat → List Nat) {a b : Nat} (h : a ≤ b) :
    (flat ch a).length ≤ (flat ch b).length := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [flat_length_succ]; omega

/-- The hooks of all chains are distinct. -/
theorem Table.flat_nodup {buckets : Array UInt32} {nodes : Array HashNode} {ch : Nat → List Nat}
    (t : Table buckets nodes ch) : ∀ n, (flat ch n).Nodup := by
  intro n
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    show (flat ch n ++ ch n).Nodup
    rw [List.nodup_append]
    refine ⟨ih, (t.nodup n).1, ?_⟩
    intro a ha b hb e
    obtain ⟨c, hc, hx⟩ := mem_flat.mp ha
    have := t.disjoint hx (by rw [e]; exact hb)
    omega

/-- Pigeonhole: the chains hold at most as many hooks as the hook array. -/
theorem Table.flat_le {buckets : Array UInt32} {nodes : Array HashNode} {ch : Nat → List Nat}
    (t : Table buckets nodes ch) (n : Nat) : (flat ch n).length ≤ nodes.size := by
  have := length_le_of_nodup_subset (A := flat ch n) (B := List.range nodes.size) (t.flat_nodup n)
    (fun a ha => by
      obtain ⟨c, _, hx⟩ := mem_flat.mp ha
      exact List.mem_range.mpr (t.mem hx).2.2)
  simpa using this

/-- `flat ch buckets.size` lists exactly the members. -/
theorem Table.member_flat {buckets : Array UInt32} {nodes : Array HashNode} {ch : Nat → List Nat}
    (t : Table buckets nodes ch) (x : Nat) : Member ch x ↔ x ∈ flat ch buckets.size := by
  rw [mem_flat]
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨b, (t.mem hb).1, hb⟩
  · rintro ⟨b, _, hb⟩
    exact ⟨b, hb⟩

/-! ## `hash_count` -/

theorem count_loop2 (nodes : Array HashNode) (bound : UInt32) :
    ∀ (xs : List Nat) (p : Nat) (x count : UInt32) (fuel : Nat),
    Chain (Nx nodes) (Pv nodes) nodes.size p x.toNat xs → nodes.size < 4294967296 →
    xs.length < fuel → count.toNat + xs.length ≤ bound.toNat →
    ∃ c' x', hash_count.loop2 nodes bound count x fuel = some (c', x') ∧
      c'.toNat = count.toNat + xs.length := by
  intro xs
  induction xs with
  | nil =>
    intro p x count fuel h _ hf _
    cases fuel with
    | zero => simp at hf
    | succ fuel =>
      have hx : x = NIL := (nil_iff x).mpr h
      rw [hash_count.loop2, if_neg (by simp [hx])]
      exact ⟨count, x, rfl, by simp⟩
  | cons y ys ih =>
    intro p x count fuel h hn hf hc
    cases fuel with
    | zero => simp at hf
    | succ fuel =>
      obtain ⟨hxy, hy, _, ht⟩ := h
      subst hxy
      simp only [List.length_cons] at hc hf
      have hx : x ≠ NIL := by
        intro c
        have := (nil_iff x).mp c
        unfold NILn at this
        omega
      have hlt : count < bound := by rw [UInt32.lt_iff_toNat_lt]; omega
      have k : ((x != NIL) && (decide (count < bound))) = true := by
        simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
        exact ⟨hx, hlt⟩
      rw [hash_count.loop2, if_pos k]
      dsimp only
      have hb := bound.toNat_lt
      have e1 : (count + (1 : UInt32)).toNat = count.toNat + 1 := add1 _ (by omega)
      obtain ⟨c', x', e, hc'⟩ := ih x.toNat (nodes.getD x.toNat (default : HashNode)).next
        (count + (1 : UInt32)) fuel ht hn (by omega) (by omega)
      exact ⟨c', x', e, by rw [hc', e1]; simp only [List.length_cons]; omega⟩

theorem count_loop1 {buckets : Array UInt32} {nodes : Array HashNode} {ch : Nat → List Nat}
    (t : Table buckets nodes ch) (n bound : UInt32) (hn : n.toNat = buckets.size)
    (hbd : bound.toNat = nodes.size) :
    ∀ (fuel : Nat) (count b : UInt32), b.toNat ≤ n.toNat →
    n.toNat - b.toNat + nodes.size < fuel → count.toNat = (flat ch b.toNat).length →
    ∃ c' b', hash_count.loop1 buckets nodes n bound count b fuel = some (c', b') ∧
      c'.toNat = (flat ch buckets.size).length := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ h; omega
  | succ fuel ih =>
    intro count b hle hf hc
    rw [hash_count.loop1]
    by_cases hlt : b < n
    · rw [if_pos (decide_eq_true hlt)]
      dsimp only
      have hlt' : b.toNat < n.toNat := UInt32.lt_iff_toNat_lt.mp hlt
      have hn32 := n.toNat_lt
      have e1 : (b + (1 : UInt32)).toNat = b.toNat + 1 := add1 _ (by omega)
      have hfl := flat_length_succ ch b.toNat
      have hle2 := t.flat_le (b.toNat + 1)
      have hl := t.length_le b.toNat
      obtain ⟨c1, x1, e, hc1⟩ := count_loop2 nodes bound (ch b.toNat) NILn
        (buckets.getD b.toNat (0 : UInt32)) count fuel (t.chain _ (by omega)) t.nsz (by omega)
        (by omega)
      simp only [e, bind, Option.bind]
      exact ih c1 (b + (1 : UInt32)) (by omega) (by omega) (by rw [e1, hfl]; omega)
    · rw [if_neg (fun c => hlt (of_decide_eq_true c))]
      have hlt' : ¬ b.toNat < n.toNat := fun c => hlt (UInt32.lt_iff_toNat_lt.mpr c)
      have : b.toNat = buckets.size := by omega
      exact ⟨count, b, rfl, by rw [hc, this]⟩

/-- `hash_count` changes nothing and returns the number of members: the
length of the concatenation of all chains, which lists every member once
(`Table.member_flat`, `Table.flat_nodup`). -/
theorem hash_count_spec {buckets : Array UInt32} {nodes : Array HashNode} {ch : Nat → List Nat}
    (t : Table buckets nodes ch) {fuel : Nat} (hf : buckets.size + nodes.size < fuel) :
    ∃ c, hash_count buckets nodes fuel = some (c, buckets, nodes) ∧
      c.toNat = (flat ch buckets.size).length := by
  have hsz := usz t.bsz
  have hbd := usz t.nsz
  have z : (0 : UInt32).toNat = 0 := rfl
  obtain ⟨c', b', e, hc⟩ := count_loop1 t buckets.size.toUInt32 nodes.size.toUInt32 hsz hbd fuel
    (0 : UInt32) (0 : UInt32) (Nat.zero_le _) (by rw [hsz, z]; omega) rfl
  unfold hash_count
  simp only [e, bind, Option.bind, pure]
  exact ⟨_, rfl, hc⟩

/-! ## `hash_find` and `hash_find_next`: the first hook with a hash -/

/-- The first hook of `xs` that stores `hash`, `NIL` when there is none. -/
def firstWith (nodes : Array HashNode) (hash : UInt64) (xs : List Nat) : Nat :=
  ((xs.filter fun y => Hs nodes y == hash).head?).getD NILn

theorem firstWith_cons_pos {nodes : Array HashNode} {hash : UInt64} {y : Nat} (ys : List Nat)
    (h : Hs nodes y = hash) : firstWith nodes hash (y :: ys) = y := by
  unfold firstWith
  rw [List.filter_cons_of_pos (by simp [h])]
  rfl

theorem firstWith_cons_neg {nodes : Array HashNode} {hash : UInt64} {y : Nat} (ys : List Nat)
    (h : Hs nodes y ≠ hash) : firstWith nodes hash (y :: ys) = firstWith nodes hash ys := by
  unfold firstWith
  rw [List.filter_cons_of_neg (by simp [h])]

/-- `firstWith` is `NIL` when no hook of the list stores the hash, and
otherwise the hook that stores it with none before it doing so. -/
theorem firstWith_spec (nodes : Array HashNode) (hash : UInt64) : ∀ (xs : List Nat),
    (firstWith nodes hash xs = NILn ∧ ∀ y ∈ xs, Hs nodes y ≠ hash) ∨
    (∃ mid rest, xs = mid ++ firstWith nodes hash xs :: rest ∧
      (∀ y ∈ mid, Hs nodes y ≠ hash) ∧ Hs nodes (firstWith nodes hash xs) = hash) := by
  intro xs
  induction xs with
  | nil => exact Or.inl ⟨rfl, fun y hy => by cases hy⟩
  | cons y ys ih =>
    by_cases hh : Hs nodes y = hash
    · right
      rw [firstWith_cons_pos ys hh]
      exact ⟨[], ys, rfl, fun z hz => (by cases hz), hh⟩
    · rw [firstWith_cons_neg ys hh]
      rcases ih with ⟨h1, h2⟩ | ⟨mid, rest, e, h1, h2⟩
      · left
        refine ⟨h1, ?_⟩
        intro z hz
        rcases List.mem_cons.mp hz with c | c
        · rw [c]; exact hh
        · exact h2 z c
      · right
        refine ⟨y :: mid, rest, by rw [List.cons_append, ← e], ?_, h2⟩
        intro z hz
        rcases List.mem_cons.mp hz with c | c
        · rw [c]; exact hh
        · exact h1 z c

theorem find_loop_first (nodes : Array HashNode) (hash : UInt64) :
    ∀ (xs : List Nat) (p : Nat) (x : UInt32) (fuel : Nat),
    Chain (Nx nodes) (Pv nodes) nodes.size p x.toNat xs → nodes.size < 4294967296 →
    xs.length < fuel →
    ∃ r, hash_find.loop1 nodes hash x fuel = some r ∧ r.toNat = firstWith nodes hash xs := by
  intro xs
  induction xs with
  | nil =>
    intro p x fuel h _ hf
    cases fuel with
    | zero => simp at hf
    | succ fuel =>
      have hx : x = NIL := (nil_iff x).mpr h
      rw [hash_find.loop1, if_neg (by simp [hx])]
      exact ⟨x, rfl, h⟩
  | cons y ys ih =>
    intro p x fuel h hn hf
    cases fuel with
    | zero => simp at hf
    | succ fuel =>
      obtain ⟨hxy, hy, _, ht⟩ := h
      subst hxy
      have hx : x ≠ NIL := by
        intro c
        have := (nil_iff x).mp c
        unfold NILn at this
        omega
      rw [hash_find.loop1]
      by_cases hh : (nodes.getD x.toNat (default : HashNode)).hash = hash
      · rw [if_neg (by
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, not_and, Classical.not_not]
          exact fun _ => hh)]
        exact ⟨x, rfl, (firstWith_cons_pos ys hh).symm⟩
      · rw [if_pos (by simp only [Bool.and_eq_true, bne_iff_ne]; exact ⟨hx, hh⟩)]
        dsimp only
        obtain ⟨r, e, hr⟩ := ih x.toNat (nodes.getD x.toNat (default : HashNode)).next fuel ht hn
          (by simpa using hf)
        exact ⟨r, e, by rw [hr, firstWith_cons_neg ys hh]⟩

/-- `hash_find` returns the first hook of the bucket's chain that stores
the hash (`NIL` when none does). -/
theorem hash_find_first {buckets : Array UInt32} {nodes : Array HashNode} {ch : Nat → List Nat}
    (t : Table buckets nodes ch) (hash : UInt64) {fuel : Nat} (hf : nodes.size < fuel) :
    ∃ r, hash_find buckets nodes hash fuel = some (r, buckets, nodes) ∧
      r.toNat = firstWith nodes hash (ch (ix buckets hash)) := by
  have hb := ix_lt t.bpos t.bsz hash
  have hl := t.length_le (ix buckets hash)
  obtain ⟨r, e, hr⟩ := find_loop_first nodes hash (ch (ix buckets hash)) NILn
    (buckets.getD (ix buckets hash) (0 : UInt32)) fuel (t.chain _ hb) t.nsz (by omega)
  refine ⟨r, ?_, hr⟩
  unfold hash_find hash_bucket
  simp only [bind, Option.bind, pure]
  have e' : hash_find.loop1 nodes hash (buckets.getD
      ((hash.toUInt32) &&& ((buckets.size.toUInt32) - (1 : UInt32))).toNat (0 : UInt32)) fuel
      = some r := e
  rw [e']

theorem find_next_loop_eq (nodes : Array HashNode) (hash : UInt64) : ∀ (fuel : Nat) (x : UInt32),
    hash_find_next.loop1 nodes hash x fuel = hash_find.loop1 nodes hash x fuel := by
  intro fuel
  induction fuel with
  | zero => intro x; rfl
  | succ fuel ih =>
    intro x
    rw [hash_find_next.loop1, hash_find.loop1]
    simp only [ih]

/-- `hash_find_next` of a member changes nothing and returns the first hook
after it in its chain that stores the same hash (`NIL` when none does). -/
theorem hash_find_next_spec {buckets : Array UInt32} {nodes : Array HashNode}
    {ch : Nat → List Nat} (t : Table buckets nodes ch) {i : UInt32} {b0 : Nat}
    {pre post : List Nat} (hin : ch b0 = pre ++ i.toNat :: post) {fuel : Nat}
    (hf : nodes.size < fuel) :
    ∃ r, hash_find_next nodes i fuel = some (r, nodes) ∧
      r.toNat = firstWith nodes (Hs nodes i.toNat) post := by
  have hmem : i.toNat ∈ ch b0 := by rw [hin]; simp
  have hb0 := (t.mem hmem).1
  have c0 := t.chain b0 hb0
  have hl := t.length_le b0
  rw [hin] at c0 hl
  have hl2 : post.length < fuel := by
    simp only [List.length_append, List.length_cons] at hl
    omega
  obtain ⟨r, e, hr⟩ := find_loop_first nodes (Hs nodes i.toNat) post i.toNat
    (nodes.getD i.toNat (default : HashNode)).next fuel c0.suffix t.nsz hl2
  refine ⟨r, ?_, hr⟩
  unfold hash_find_next
  simp only [bind, Option.bind, pure]
  rw [find_next_loop_eq]
  have e' : hash_find.loop1 nodes (nodes.getD i.toNat (default : HashNode)).hash
      (nodes.getD i.toNat (default : HashNode)).next fuel = some r := e
  rw [e']

/-! ## `hash_validate` -/

/-- The chain from a link is determined by the links. -/
theorem Chain.unique {Nx Pv : Nat → Nat} {m : Nat} (hm : m ≤ NILn) :
    ∀ {xs ys : List Nat} {p x : Nat}, Chain Nx Pv m p x xs → Chain Nx Pv m p x ys → xs = ys := by
  intro xs
  induction xs with
  | nil =>
    intro ys p x h1 h2
    cases ys with
    | nil => rfl
    | cons y ys =>
      obtain ⟨e, hy, _, _⟩ := h2
      have : x = NILn := h1
      omega
  | cons a as ih =>
    intro ys p x h1 h2
    obtain ⟨e1, ha, _, t1⟩ := h1
    cases ys with
    | nil =>
      have : x = NILn := h2
      omega
    | cons y ys =>
      obtain ⟨e2, _, _, t2⟩ := h2
      have e3 : y = a := by omega
      rw [e3] at t2 ⊢
      rw [ih t1 t2]

theorem vloop2_false (buckets : Array UInt32) (nodes : Array HashNode) (bound steps b previous x : UInt32)
    (fuel : Nat) :
    hash_validate.loop2 buckets nodes bound false steps b previous x (fuel + 1)
      = some (buckets, false, steps, previous, x) := by
  rw [hash_validate.loop2, if_neg (by simp)]
  rfl

theorem vloop1_false (buckets : Array UInt32) (nodes : Array HashNode) (n bound steps b : UInt32)
    (fuel : Nat) :
    hash_validate.loop1 buckets nodes n bound false steps b (fuel + 1)
      = some (buckets, false, steps, b) := by
  rw [hash_validate.loop1, if_neg (by simp)]
  rfl

/-- One round of the inner loop that fails a check. -/
theorem vloop2_fail (buckets : Array UInt32) (nodes : Array HashNode) (bound steps b previous x : UInt32)
    (fuel : Nat) (hx : x ≠ NIL)
    (hbad : ¬ (x.toNat < bound.toNat ∧ steps.toNat < bound.toNat ∧
      Pv nodes x.toNat = previous.toNat ∧ ix buckets (Hs nodes x.toNat) = b.toNat)) :
    hash_validate.loop2 buckets nodes bound true steps b previous x (fuel + 1)
      = hash_validate.loop2 buckets nodes bound false steps b previous x fuel := by
  have hc : (true && (x != NIL)) = true := by simp [hx]
  rw [hash_validate.loop2, if_pos hc]
  by_cases h1 : x.toNat < bound.toNat ∧ steps.toNat < bound.toNat
  · have k : ¬ ((decide (x >= bound)) || (decide (steps >= bound))) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, ge_iff_le, UInt32.le_iff_toNat_le]
      omega
    rw [if_neg k]
    by_cases h2 : (nodes.getD x.toNat (default : HashNode)).prev = previous
    · have k2 : ¬ ((nodes.getD x.toNat (default : HashNode)).prev != previous) = true := by
        rw [bne_iff_ne]; exact fun c => c h2
      rw [if_neg k2]
      have h3 : ((nodes.getD x.toNat (default : HashNode)).hash.toUInt32 &&&
          (buckets.size.toUInt32 - (1 : UInt32))) ≠ b := by
        intro c
        apply hbad
        refine ⟨h1.1, h1.2, ?_, ?_⟩
        · show (nodes.getD x.toNat (default : HashNode)).prev.toNat = previous.toNat
          rw [h2]
        · show ((nodes.getD x.toNat (default : HashNode)).hash.toUInt32 &&&
            (buckets.size.toUInt32 - (1 : UInt32))).toNat = b.toNat
          rw [c]
      have k3 : (((nodes.getD x.toNat (default : HashNode)).hash.toUInt32 &&&
          (buckets.size.toUInt32 - (1 : UInt32))) != b) = true := by
        rw [bne_iff_ne]; exact h3
      simp only [hash_bucket, bind, Option.bind, pure, k3, ↓reduceIte]
    · have k2 : ((nodes.getD x.toNat (default : HashNode)).prev != previous) = true := by
        rw [bne_iff_ne]; exact h2
      rw [if_pos k2]
      simp only [bind, Option.bind, pure, ↓reduceIte]
  · have k : ((decide (x >= bound)) || (decide (steps >= bound))) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, ge_iff_le, UInt32.le_iff_toNat_le]
      omega
    rw [if_pos k]
    simp only [bind, Option.bind, pure]

/-- One round of the inner loop that passes every check. -/
theorem vloop2_pass (buckets : Array UInt32) (nodes : Array HashNode) (bound steps b previous x : UInt32)
    (fuel : Nat) (hx : x ≠ NIL)
    (hgood : x.toNat < bound.toNat ∧ steps.toNat < bound.toNat ∧
      Pv nodes x.toNat = previous.toNat ∧ ix buckets (Hs nodes x.toNat) = b.toNat) :
    hash_validate.loop2 buckets nodes bound true steps b previous x (fuel + 1)
      = hash_validate.loop2 buckets nodes bound true (steps + (1 : UInt32)) b x
          (nodes.getD x.toNat (default : HashNode)).next fuel := by
  have hc : (true && (x != NIL)) = true := by simp [hx]
  rw [hash_validate.loop2, if_pos hc]
  have k : ¬ ((decide (x >= bound)) || (decide (steps >= bound))) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, ge_iff_le, UInt32.le_iff_toNat_le]
    omega
  rw [if_neg k]
  have h2 : (nodes.getD x.toNat (default : HashNode)).prev = previous :=
    UInt32.toNat_inj.mp hgood.2.2.1
  have k2 : ¬ ((nodes.getD x.toNat (default : HashNode)).prev != previous) = true := by
    rw [bne_iff_ne]; exact fun c => c h2
  rw [if_neg k2]
  have h3 : ((nodes.getD x.toNat (default : HashNode)).hash.toUInt32 &&&
      (buckets.size.toUInt32 - (1 : UInt32))) = b := UInt32.toNat_inj.mp hgood.2.2.2
  have k3 : (((nodes.getD x.toNat (default : HashNode)).hash.toUInt32 &&&
      (buckets.size.toUInt32 - (1 : UInt32))) != b) = false := by
    rw [h3]; simp
  simp only [hash_bucket, bind, Option.bind, pure, k3, Bool.false_eq_true, ↓reduceIte]

/-- The inner loop of `hash_validate` from any state: it returns, and it
keeps `ok` exactly when the links from `x` spell a chain of bucket `b`
that fits the remaining step budget. -/
theorem validate_loop2 (buckets : Array UInt32) (nodes : Array HashNode) (bound b : UInt32)
    (hbd : bound.toNat = nodes.size) :
    ∀ (fuel : Nat) (steps previous x : UInt32), steps.toNat ≤ bound.toNat →
    bound.toNat - steps.toNat + 2 ≤ fuel →
    ∃ ok s' p' x', hash_validate.loop2 buckets nodes bound true steps b previous x fuel
        = some (buckets, ok, s', p', x') ∧ s'.toNat ≤ bound.toNat ∧
      ((ok = true ∧ ∃ xs, Chain (Nx nodes) (Pv nodes) nodes.size previous.toNat x.toNat xs ∧
          (∀ y ∈ xs, ix buckets (Hs nodes y) = b.toNat) ∧
          s'.toNat = steps.toNat + xs.length) ∨
       (ok = false ∧ ∀ xs, Chain (Nx nodes) (Pv nodes) nodes.size previous.toNat x.toNat xs →
          (∀ y ∈ xs, ix buckets (Hs nodes y) = b.toNat) →
          bound.toNat < steps.toNat + xs.length)) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ h; omega
  | succ fuel ih =>
    intro steps previous x hs hf
    have hb32 := bound.toNat_lt
    by_cases hx : x = NIL
    · have e : hash_validate.loop2 buckets nodes bound true steps b previous x (fuel + 1)
          = some (buckets, true, steps, previous, x) := by
        rw [hash_validate.loop2, if_neg (by simp [hx])]
        rfl
      exact ⟨true, steps, previous, x, e, hs, Or.inl ⟨rfl, [], (nil_iff x).mp hx,
        fun y hy => (by cases hy), rfl⟩⟩
    · have hxn : x.toNat ≠ NILn := fun c => hx ((nil_iff x).mpr c)
      by_cases hgood : x.toNat < bound.toNat ∧ steps.toNat < bound.toNat ∧
          Pv nodes x.toNat = previous.toNat ∧ ix buckets (Hs nodes x.toNat) = b.toNat
      · rw [vloop2_pass buckets nodes bound steps b previous x fuel hx hgood]
        obtain ⟨h1, h2, h3, h4⟩ := hgood
        have e1 : (steps + (1 : UInt32)).toNat = steps.toNat + 1 := add1 _ (by omega)
        obtain ⟨ok, s', p', x', e, hs', hr⟩ := ih (steps + (1 : UInt32)) x
          (nodes.getD x.toNat (default : HashNode)).next (by omega) (by omega)
        refine ⟨ok, s', p', x', e, hs', ?_⟩
        rcases hr with ⟨hok, xs, hch, hhome, hlen⟩ | ⟨hok, hno⟩
        · left
          refine ⟨hok, x.toNat :: xs, ⟨rfl, by omega, h3, hch⟩, ?_, ?_⟩
          · intro y hy
            rcases List.mem_cons.mp hy with c | c
            · rw [c]; exact h4
            · exact hhome y c
          · rw [hlen, e1]; simp only [List.length_cons]; omega
        · right
          refine ⟨hok, ?_⟩
          intro xs hch hhome
          obtain ⟨ys, e⟩ := hch.head_ne hxn
          rw [e] at hch hhome
          have := hno ys hch.2.2.2 (fun y hy => hhome y (by simp [hy]))
          rw [e]
          simp only [List.length_cons]
          omega
      · rw [vloop2_fail buckets nodes bound steps b previous x fuel hx hgood]
        cases fuel with
        | zero => omega
        | succ fuel =>
          rw [vloop2_false]
          refine ⟨false, steps, previous, x, rfl, hs, Or.inr ⟨rfl, ?_⟩⟩
          intro xs hch hhome
          obtain ⟨ys, e⟩ := hch.head_ne hxn
          rw [e] at hch hhome
          have hh := hhome x.toNat (by simp)
          obtain ⟨_, hlt, hp, _⟩ := hch
          rw [e]
          simp only [List.length_cons]
          apply Classical.byContradiction
          intro c
          exact hgood ⟨by omega, by omega, hp, hh⟩

/-- The outer loop of `hash_validate` from bucket `b`: it returns; when it
keeps `ok` the remaining buckets have chains; and it keeps `ok` when they
have chains that fit the remaining step budget. -/
theorem validate_loop1 (buckets : Array UInt32) (nodes : Array HashNode) (n bound : UInt32)
    (hbd : bound.toNat = nodes.size) :
    ∀ (fuel : Nat) (steps b : UInt32), b.toNat ≤ n.toNat → steps.toNat ≤ bound.toNat →
    n.toNat - b.toNat + bound.toNat + 2 < fuel →
    ∃ ok s' b', hash_validate.loop1 buckets nodes n bound true steps b fuel
        = some (buckets, ok, s', b') ∧
      (ok = true → ∃ f : Nat → List Nat, ∀ c, b.toNat ≤ c → c < n.toNat →
          Chain (Nx nodes) (Pv nodes) nodes.size NILn (Bk buckets c) (f c) ∧
          ∀ y ∈ f c, ix buckets (Hs nodes y) = c) ∧
      (∀ ch : Nat → List Nat, (∀ c, b.toNat ≤ c → c < n.toNat →
          Chain (Nx nodes) (Pv nodes) nodes.size NILn (Bk buckets c) (ch c) ∧
          ∀ y ∈ ch c, ix buckets (Hs nodes y) = c) →
        steps.toNat + (flat ch n.toNat).length ≤ bound.toNat + (flat ch b.toNat).length →
        ok = true) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ h; omega
  | succ fuel ih =>
    intro steps b hle hs hf
    have hb32 := bound.toNat_lt
    have hm : nodes.size ≤ NILn := by unfold NILn; omega
    rw [hash_validate.loop1]
    by_cases hlt : b < n
    · have k : (true && (decide (b < n))) = true := by simp [hlt]
      rw [if_pos k]
      dsimp only
      have hlt' : b.toNat < n.toNat := UInt32.lt_iff_toNat_lt.mp hlt
      have hn32 := n.toNat_lt
      have e1 : (b + (1 : UInt32)).toNat = b.toNat + 1 := add1 _ (by omega)
      obtain ⟨ok, s1, p1, x1, e, hs1, hr⟩ := validate_loop2 buckets nodes bound b hbd fuel steps
        NIL (buckets.getD b.toNat (0 : UInt32)) hs (by omega)
      simp only [e, bind, Option.bind]
      rcases hr with ⟨hok, xs, hch, hhome, hlen⟩ | ⟨hok, hno⟩
      · rw [hok]
        have hch' : Chain (Nx nodes) (Pv nodes) nodes.size NILn (Bk buckets b.toNat) xs := hch
        obtain ⟨ok2, s2, b2, e2, hsound, hcomp⟩ := ih s1 (b + (1 : UInt32)) (by omega) hs1
          (by omega)
        refine ⟨ok2, s2, b2, e2, ?_, ?_⟩
        · intro h2
          obtain ⟨f, hf2⟩ := hsound h2
          refine ⟨fun c => if c = b.toNat then xs else f c, ?_⟩
          intro c hc1 hc2
          by_cases hcb : c = b.toNat
          · rw [hcb]
            simp only [↓reduceIte]
            exact ⟨hch', hhome⟩
          · simp only [hcb, ↓reduceIte]
            exact hf2 c (by omega) hc2
        · intro ch hall hsum
          have hbb := hall b.toNat (Nat.le_refl _) hlt'
          have exs : xs = ch b.toNat := Chain.unique hm hch' hbb.1
          apply hcomp ch (fun c hc1 hc2 => hall c (by omega) hc2)
          have hfl := flat_length_succ ch b.toNat
          rw [e1, hlen, exs, hfl]
          omega
      · rw [hok]
        cases fuel with
        | zero => omega
        | succ fuel =>
          rw [vloop1_false]
          refine ⟨false, s1, b + (1 : UInt32), rfl, fun h => (by cases h), ?_⟩
          intro ch hall hsum
          have hbb := hall b.toNat (Nat.le_refl _) hlt'
          have h3 := hno (ch b.toNat) hbb.1 hbb.2
          have mono := flat_length_mono ch (a := b.toNat + 1) (b := n.toNat) (by omega)
          have hfl := flat_length_succ ch b.toNat
          exfalso
          omega
    · have k : ¬ (true && (decide (b < n))) = true := by simp [hlt]
      rw [if_neg k]
      have hlt' : ¬ b.toNat < n.toNat := fun c => hlt (UInt32.lt_iff_toNat_lt.mpr c)
      refine ⟨true, steps, b, rfl, fun _ => ⟨fun _ => [], fun c h1 h2 => by omega⟩, fun _ _ _ => rfl⟩

/-- `hash_validate` decides the invariant: for arrays whose sizes fit
`u32` it returns, changes nothing, and is true exactly when the arrays are
a `Table` for some chains. Nothing is assumed about their contents. -/
theorem hash_validate_decides {buckets : Array UInt32} {nodes : Array HashNode}
    (hb : buckets.size < 4294967296) (hn : nodes.size < 4294967296) {fuel : Nat}
    (hf : buckets.size + nodes.size + 3 < fuel) :
    ∃ ok, hash_validate buckets nodes fuel = some (ok, buckets, nodes) ∧
      (ok = true ↔ ∃ ch, Table buckets nodes ch) := by
  have hsz := usz hb
  have hbd := usz hn
  have z : (0 : UInt32).toNat = 0 := rfl
  unfold hash_validate
  dsimp only
  by_cases h0 : buckets.size.toUInt32 = 0
  · have hz : buckets.size = 0 := by rw [← hsz]; exact (Heap.eq_zero_iff _).mp h0
    have k : (buckets.size.toUInt32 != (0 : UInt32)) = false := by rw [h0]; rfl
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [k, vloop1_false]
      refine ⟨false, rfl, fun h => (by cases h), ?_⟩
      rintro ⟨ch, t⟩
      have := t.bpos
      omega
  · have hpos : 0 < buckets.size := by
      apply Nat.pos_of_ne_zero
      intro c
      exact h0 (by rw [c]; rfl)
    have k : (buckets.size.toUInt32 != (0 : UInt32)) = true := by rw [bne_iff_ne]; exact h0
    rw [k]
    obtain ⟨ok, s', b', e, hsound, hcomp⟩ := validate_loop1 buckets nodes buckets.size.toUInt32
      nodes.size.toUInt32 hbd fuel (0 : UInt32) (0 : UInt32) (Nat.zero_le _) (Nat.zero_le _)
      (by rw [hsz, hbd, z]; omega)
    simp only [e, bind, Option.bind, pure]
    refine ⟨ok, rfl, ?_, ?_⟩
    · intro h
      obtain ⟨f, hf2⟩ := hsound h
      refine ⟨fun c => if c < buckets.size then f c else [], hpos, hb, hn, ?_, ?_, ?_⟩
      · intro c hc
        simp only [hc, ↓reduceIte]
        exact (hf2 c (by rw [z]; omega) (by rw [hsz]; exact hc)).1
      · intro c hc x hx
        simp only [hc, ↓reduceIte] at hx
        exact (hf2 c (by rw [z]; omega) (by rw [hsz]; exact hc)).2 x hx
      · intro c hc
        have : ¬ c < buckets.size := by omega
        simp only [this, ↓reduceIte]
    · rintro ⟨ch, t⟩
      apply hcomp ch
      · intro c _ hc
        rw [hsz] at hc
        exact ⟨t.chain c hc, t.home c hc⟩
      · have := t.flat_le buckets.size
        rw [hsz, hbd, z]
        show 0 + (flat ch buckets.size).length ≤ nodes.size + 0
        omega

/-! ## Safe mode on a table -/

/-- `hash_try_insert` on a table, for every hook index: out of range and
a linked hook are reported with both arrays unchanged; an unlinked hook is
inserted. -/
theorem hash_try_insert_table {buckets : Array UInt32} {nodes : Array HashNode}
    {ch : Nat → List Nat} (t : Table buckets nodes ch) (i : UInt32) (fuel : Nat) :
    ∃ r buckets' nodes', hash_try_insert buckets nodes i fuel = some (r, buckets', nodes') ∧
      (nodes.size ≤ i.toNat → r = .Err .OutOfBounds ∧ buckets' = buckets ∧ nodes' = nodes) ∧
      (i.toNat < nodes.size → Pv nodes i.toNat ≠ i.toNat →
        r = .Err .AlreadyLinked ∧ buckets' = buckets ∧ nodes' = nodes) ∧
      (i.toNat < nodes.size → Pv nodes i.toNat = i.toNat → r = .Ok i ∧
        Table buckets' nodes' (upd ch (ix buckets (Hs nodes i.toNat))
          (i.toNat :: ch (ix buckets (Hs nodes i.toNat)))) ∧
        Hs nodes' = Hs nodes ∧ buckets'.size = buckets.size ∧ nodes'.size = nodes.size) := by
  have hbne : buckets.size.toUInt32 ≠ 0 := by
    intro c
    have := (Heap.eq_zero_iff _).mp c
    rw [usz t.bsz] at this
    have := t.bpos
    omega
  by_cases hi : i.toNat < nodes.size
  · by_cases hp : Pv nodes i.toNat = i.toNat
    · have hprev : (nodes.getD i.toNat (default : HashNode)).prev = i := UInt32.toNat_inj.mp hp
      obtain ⟨b', n', e, tt, eH, sb, sn⟩ := hash_insert_spec t hi (fun b => t.unlinked hp b) fuel
      have h1 : ¬ i ≥ nodes.size.toUInt32 := by rw [hash_ge_size t.nsz]; omega
      have k1 : ((decide (i >= nodes.size.toUInt32)) || (buckets.size.toUInt32 == (0 : UInt32)))
          = false := by simp [h1, hbne]
      have k2 : ((nodes.getD i.toNat (default : HashNode)).prev != i) = false := by
        rw [hprev]; simp
      unfold hash_try_insert
      rw [k1, k2]
      simp only [e, bind, Option.bind, pure, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, _, _, rfl, fun h => by omega, fun _ h => absurd hp h,
        fun _ _ => ⟨rfl, tt, eH, sb, sn⟩⟩
    · have hprev : (nodes.getD i.toNat (default : HashNode)).prev ≠ i :=
        fun c => hp (by show (nodes.getD i.toNat (default : HashNode)).prev.toNat = i.toNat; rw [c])
      exact ⟨_, _, _, hash_try_insert_already_linked t.nsz hi hbne hprev fuel, fun h => by omega,
        fun _ _ => ⟨rfl, rfl, rfl⟩, fun _ h => absurd h hp⟩
  · exact ⟨_, _, _, hash_try_insert_out_of_bounds t.nsz (by omega) fuel,
      fun _ => ⟨rfl, rfl, rfl⟩, fun h => absurd h hi, fun h => absurd h hi⟩

/-- `hash_try_insert_unique` on a table, for every hook index: out of
range and a linked hook are reported with both arrays unchanged; an
unlinked hook is inserted when no member stores its hash, and reported as
a duplicate with both arrays unchanged otherwise. -/
theorem hash_try_insert_unique_table {buckets : Array UInt32} {nodes : Array HashNode}
    {ch : Nat → List Nat} (t : Table buckets nodes ch) (i : UInt32) {fuel : Nat}
    (hf : nodes.size < fuel) :
    ∃ r buckets' nodes', hash_try_insert_unique buckets nodes i fuel = some (r, buckets', nodes') ∧
      (nodes.size ≤ i.toNat → r = .Err .OutOfBounds ∧ buckets' = buckets ∧ nodes' = nodes) ∧
      (i.toNat < nodes.size → Pv nodes i.toNat ≠ i.toNat →
        r = .Err .AlreadyLinked ∧ buckets' = buckets ∧ nodes' = nodes) ∧
      (i.toNat < nodes.size → Pv nodes i.toNat = i.toNat →
        (∃ y, Member ch y ∧ Hs nodes y = Hs nodes i.toNat) →
        r = .Err .Duplicate ∧ buckets' = buckets ∧ nodes' = nodes) ∧
      (i.toNat < nodes.size → Pv nodes i.toNat = i.toNat →
        (∀ y, Member ch y → Hs nodes y ≠ Hs nodes i.toNat) → r = .Ok i ∧
        Table buckets' nodes' (upd ch (ix buckets (Hs nodes i.toNat))
          (i.toNat :: ch (ix buckets (Hs nodes i.toNat)))) ∧
        Hs nodes' = Hs nodes ∧ buckets'.size = buckets.size ∧ nodes'.size = nodes.size) := by
  have hbne : buckets.size.toUInt32 ≠ 0 := by
    intro c
    have := (Heap.eq_zero_iff _).mp c
    rw [usz t.bsz] at this
    have := t.bpos
    omega
  by_cases hi : i.toNat < nodes.size
  · by_cases hp : Pv nodes i.toNat = i.toNat
    · have hprev : (nodes.getD i.toNat (default : HashNode)).prev = i := UInt32.toNat_inj.mp hp
      have hout : ∀ b, i.toNat ∉ ch b := fun b => t.unlinked hp b
      obtain ⟨r, b', n', e, hr⟩ := hash_insert_unique_spec t hi hout hf
      have h1 : ¬ i ≥ nodes.size.toUInt32 := by rw [hash_ge_size t.nsz]; omega
      have k1 : ((decide (i >= nodes.size.toUInt32)) || (buckets.size.toUInt32 == (0 : UInt32)))
          = false := by simp [h1, hbne]
      have k2 : ((nodes.getD i.toNat (default : HashNode)).prev != i) = false := by
        rw [hprev]; simp
      unfold hash_try_insert_unique
      rw [k1, k2]
      simp only [e, bind, Option.bind, pure, Bool.false_eq_true, ↓reduceIte]
      rcases hr with ⟨hri, hnone, tt, eH, sb, sn⟩ | ⟨hmem, hh, eb, en⟩
      · have k3 : (r == i) = true := by rw [hri]; simp
        rw [k3]
        refine ⟨_, _, _, rfl, fun h => by omega, fun _ h => absurd hp h, ?_,
          fun _ _ _ => ⟨rfl, tt, eH, sb, sn⟩⟩
        rintro _ _ ⟨y, ⟨b, hy⟩, hyh⟩
        exact absurd hyh (hnone b y hy)
      · have hne : r ≠ i := by
          intro c
          rw [c] at hmem
          exact hout _ hmem
        have k3 : (r == i) = false := by rw [beq_eq_false_iff_ne]; exact hne
        rw [k3]
        refine ⟨_, _, _, rfl, fun h => by omega, fun _ h => absurd hp h,
          fun _ _ _ => ⟨rfl, eb, en⟩, ?_⟩
        intro _ _ hall
        exact absurd hh (hall _ ⟨_, hmem⟩)
    · have hprev : (nodes.getD i.toNat (default : HashNode)).prev ≠ i :=
        fun c => hp (by show (nodes.getD i.toNat (default : HashNode)).prev.toNat = i.toNat; rw [c])
      have h1 : ¬ i ≥ nodes.size.toUInt32 := by rw [hash_ge_size t.nsz]; omega
      have k1 : ((decide (i >= nodes.size.toUInt32)) || (buckets.size.toUInt32 == (0 : UInt32)))
          = false := by simp [h1, hbne]
      have k2 : ((nodes.getD i.toNat (default : HashNode)).prev != i) = true := by
        rw [bne_iff_ne]; exact hprev
      unfold hash_try_insert_unique
      rw [k1, k2]
      simp only [bind, Option.bind, pure, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, _, _, rfl, fun h => by omega, fun _ _ => ⟨rfl, rfl, rfl⟩, fun _ h => absurd h hp,
        fun _ h => absurd h hp⟩
  · exact ⟨_, _, _, hash_try_insert_unique_out_of_bounds t.nsz (by omega) fuel,
      fun _ => ⟨rfl, rfl, rfl⟩, fun h => absurd h hi, fun h => absurd h hi, fun h => absurd h hi⟩

/-- `hash_erase` returns for every argument. -/
theorem hash_erase_total (buckets : Array UInt32) (nodes : Array HashNode) (i : UInt32) (fuel : Nat) :
    ∃ buckets' nodes', hash_erase buckets nodes i fuel = some ((), buckets', nodes') := by
  unfold hash_erase hash_bucket
  dsimp only
  split <;> split <;> exact ⟨_, _, rfl⟩

/-! ### `hash_holds`: the membership walk of `hash_try_erase` -/

theorem holds_loop (nodes : Array HashNode) (i : UInt32) (hn : nodes.size < 4294967296)
    (hi : i.toNat < nodes.size) :
    ∀ (xs : List Nat) (p : Nat) (x steps : UInt32) (fuel : Nat),
    Chain (Nx nodes) (Pv nodes) nodes.size p x.toNat xs →
    steps.toNat + xs.length ≤ nodes.size → xs.length < fuel →
    ∃ r s, hash_holds.loop1 nodes i nodes.size.toUInt32 x steps fuel = some (r, s) ∧
      (r = i ↔ i.toNat ∈ xs) := by
  intro xs
  induction xs with
  | nil =>
    intro p x steps fuel h _ hf
    cases fuel with
    | zero => simp at hf
    | succ fuel =>
      have hx : x.toNat = NILn := h
      have h2 : ¬ x < nodes.size.toUInt32 := by
        rw [UInt32.lt_iff_toNat_lt, usz hn, hx]
        unfold NILn
        omega
      have hxi : x ≠ i := by
        intro c
        rw [c] at hx
        unfold NILn at hx
        omega
      rw [hash_holds.loop1, if_neg (by simp [h2])]
      exact ⟨x, steps, rfl, by simp [hxi]⟩
  | cons y ys ih =>
    intro p x steps fuel h hs hf
    cases fuel with
    | zero => simp at hf
    | succ fuel =>
      obtain ⟨hxy, hy, _, ht⟩ := h
      simp only [List.length_cons] at hs hf
      rw [hash_holds.loop1]
      by_cases hxi : x = i
      · rw [if_neg (by simp [hxi])]
        exact ⟨x, steps, rfl, by simp [hxi, ← hxy]⟩
      · have h2 : x < nodes.size.toUInt32 := by
          rw [UInt32.lt_iff_toNat_lt, usz hn, hxy]
          exact hy
        have h3 : steps < nodes.size.toUInt32 := by
          rw [UInt32.lt_iff_toNat_lt, usz hn]
          omega
        rw [if_pos (by simp [hxi, h2, h3])]
        dsimp only
        have hne : i.toNat ≠ y := fun c => hxi (UInt32.toNat_inj.mp (hxy.trans c.symm))
        obtain ⟨r, s, e, hr⟩ := ih x.toNat (nodes.getD x.toNat (default : HashNode)).next
          (steps + 1) fuel (by rw [hxy]; exact ht) (by rw [add1 _ (by omega)]; omega) (by omega)
        exact ⟨r, s, e, by rw [hr]; simp [hne]⟩

/-- **`hash_holds` decides membership of the set**: on a table and a hook
index in range it returns true exactly when the hook is in a chain,
whatever the links of a hook outside the chains are; nothing changes. -/
theorem hash_holds_spec {buckets : Array UInt32} {nodes : Array HashNode} {ch : Nat → List Nat}
    (t : Table buckets nodes ch) {i : UInt32} (hi : i.toNat < nodes.size) {fuel : Nat}
    (hf : nodes.size < fuel) :
    ∃ r, hash_holds buckets nodes i fuel = some (r, buckets, nodes) ∧
      (r = true ↔ ∃ b, i.toNat ∈ ch b) := by
  have hb := ix_lt t.bpos t.bsz (Hs nodes i.toNat)
  have hl := t.length_le (ix buckets (Hs nodes i.toNat))
  obtain ⟨r, s, e, hr⟩ := holds_loop nodes i t.nsz hi (ch (ix buckets (Hs nodes i.toNat))) NILn
    (buckets.getD (ix buckets (Hs nodes i.toNat)) (0 : UInt32)) 0 fuel (t.chain _ hb)
    (by have : (0 : UInt32).toNat = 0 := rfl; omega) (by omega)
  refine ⟨r == i, ?_, ?_⟩
  · unfold hash_holds hash_bucket
    simp only [bind, Option.bind, pure]
    have e' : hash_holds.loop1 nodes i nodes.size.toUInt32 (buckets.getD
        (((nodes.getD i.toNat (default : HashNode)).hash.toUInt32) &&&
          ((buckets.size.toUInt32) - (1 : UInt32))).toNat (0 : UInt32)) 0 fuel = some (r, s) := e
    rw [e']
  · rw [beq_iff_eq, hr]
    constructor
    · exact fun h => ⟨_, h⟩
    · rintro ⟨b, h⟩
      have := (t.mem h).2.1
      rw [this]
      exact h

/-- `hash_try_erase` on a table, for every hook index, with fuel above the
number of hooks: out of range is reported; a hook in no chain (unlinked,
holding stale links, or linked under another bucket array) is reported as
`NotLinked`; both leave the arrays unchanged. A member is erased. -/
theorem hash_try_erase_table {buckets : Array UInt32} {nodes : Array HashNode}
    {ch : Nat → List Nat} (t : Table buckets nodes ch) (i : UInt32) {fuel : Nat}
    (hf : nodes.size < fuel) :
    ∃ r buckets' nodes', hash_try_erase buckets nodes i fuel = some (r, buckets', nodes') ∧
      (nodes.size ≤ i.toNat → r = .Err .OutOfBounds ∧ buckets' = buckets ∧ nodes' = nodes) ∧
      (i.toNat < nodes.size → (∀ b, i.toNat ∉ ch b) →
        r = .Err .NotLinked ∧ buckets' = buckets ∧ nodes' = nodes) ∧
      (∀ b0, i.toNat ∈ ch b0 → r = .Ok i ∧ ∃ pre post, ch b0 = pre ++ i.toNat :: post ∧
        Table buckets' nodes' (upd ch b0 (pre ++ post)) ∧ Hs nodes' = Hs nodes ∧
        Pv nodes' i.toNat = i.toNat ∧ buckets'.size = buckets.size ∧ nodes'.size = nodes.size) := by
  have hbne : buckets.size.toUInt32 ≠ 0 := by
    intro c
    have := (Heap.eq_zero_iff _).mp c
    rw [usz t.bsz] at this
    have := t.bpos
    omega
  by_cases hi : i.toNat < nodes.size
  · by_cases hp : Pv nodes i.toNat = i.toNat
    · have hprev : (nodes.getD i.toNat (default : HashNode)).prev = i := UInt32.toNat_inj.mp hp
      exact ⟨_, _, _, hash_try_erase_not_linked t.nsz hi hbne hprev fuel, fun h => by omega,
        fun _ _ => ⟨rfl, rfl, rfl⟩, fun b0 h => absurd h (t.unlinked hp b0)⟩
    · have hprev : (nodes.getD i.toNat (default : HashNode)).prev ≠ i :=
        fun c => hp (by show (nodes.getD i.toNat (default : HashNode)).prev.toNat = i.toNat; rw [c])
      have h1 : ¬ i ≥ nodes.size.toUInt32 := by rw [hash_ge_size t.nsz]; omega
      have k1 : ((decide (i >= nodes.size.toUInt32)) || (buckets.size.toUInt32 == (0 : UInt32)))
          = false := by simp [h1, hbne]
      have k2 : ((nodes.getD i.toNat (default : HashNode)).prev == i) = false := by
        rw [beq_eq_false_iff_ne]; exact hprev
      obtain ⟨hr, eh, hiff⟩ := hash_holds_spec t hi hf
      by_cases hmem : ∃ b0, i.toNat ∈ ch b0
      · obtain ⟨b0, hin⟩ := hmem
        have hrt : hr = true := hiff.mpr ⟨b0, hin⟩
        subst hrt
        obtain ⟨b', n', pre, post, e, he, tt, eH, eP, sb, sn⟩ := hash_erase_spec t hin fuel
        unfold hash_try_erase
        rw [k1, k2]
        simp only [eh, e, bind, Option.bind, pure, Bool.false_eq_true, ↓reduceIte, Bool.not_true]
        refine ⟨_, _, _, rfl, fun h => by omega, fun _ h => absurd hin (h b0), ?_⟩
        intro b1 hin1
        have ebb : b1 = b0 := t.disjoint hin1 hin
        rw [ebb]
        exact ⟨rfl, pre, post, he, tt, eH, eP, sb, sn⟩
      · have hrf : hr = false := by
          cases hr with
          | false => rfl
          | true => exact absurd (hiff.mp rfl) hmem
        subst hrf
        unfold hash_try_erase
        rw [k1, k2]
        simp only [eh, bind, Option.bind, pure, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
        exact ⟨_, _, _, rfl, fun h => by omega, fun _ _ => ⟨rfl, rfl, rfl⟩,
          fun b0 h => absurd ⟨b0, h⟩ hmem⟩
  · exact ⟨_, _, _, hash_try_erase_out_of_bounds t.nsz (by omega) fuel,
      fun _ => ⟨rfl, rfl, rfl⟩, fun h => absurd h hi, fun b0 h => absurd (t.mem h).2.2 hi⟩

/-! ## `hash_try_erase` refuses a hook with stale links

Evaluated by the kernel on the extraction. -/

/-- One bucket holding the chain of hooks 0 and 2; hook 1 is in no chain
and its `prev` link names hook 0 (a stale or foreign hook). -/
def staleNodes : Array HashNode := #[⟨1, 2, NIL⟩, ⟨3, NIL, 0⟩, ⟨2, NIL, 0⟩]

/-- `hash_try_erase` of a hook that is linked and in no chain of the bucket
array returns `Err NotLinked` and changes neither array: hash 2 is found at
hook 2 before and after. (Before the membership walk `hash_holds` was added
the check was `prev != i` alone, the call returned `Ok`, and hook 2 was cut
out of its chain.) -/
theorem try_erase_stale_refused :
    (hash_validate #[0] staleNodes 40).map (·.1) = some true ∧
    (hash_find #[0] staleNodes 2 40).map (·.1) = some 2 ∧
    hash_try_erase #[0] staleNodes 1 40 = some (.Err .NotLinked, #[0], staleNodes) := by decide

end Oak.Stdlib.Intrusive.HashSet

