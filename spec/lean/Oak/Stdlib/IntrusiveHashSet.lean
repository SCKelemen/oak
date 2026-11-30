import Oak.Stdlib.IntrusiveHeapValidate

/-!
# Oak.Stdlib.IntrusiveHashSet — the extracted chained hash set refines its chains

Universal theorems about the chained hash set of
`stdlib/intrusive_hash.oak`, on the extraction, for one bucket array (the
set outside an incremental rehash).

## The invariant and the abstract value

`Table buckets nodes ch`: the bucket array is nonempty and both array
sizes fit `u32`; for every bucket `b`, the chain from `buckets[b]` spells
the list `ch b` of hook indices (`Chain`: every hook in range, the `next`
walk ends in `NIL`, `prev` is the hook before, `NIL` for the first); and
every hook of `ch b` stores a hash whose bucket index (`ix`, the mask of
`hash_bucket`) is `b`. The length of the bucket array need not be a power
of two. The abstract value is `ch`; the set of members is `Member ch`.
Distinctness of the hooks of a chain and of different chains is a
consequence (`Table.nodup`, `Table.disjoint`), and so is that an unlinked
hook (`prev` at itself) is in no chain (`Table.unlinked`).

## What is proved

- `hash_find_spec`, `hash_find_member`: with fuel above the number of
  hooks, `hash_find` changes nothing and returns a member that stores the
  hash exactly when one exists (the first in its chain), `NIL` otherwise.
- `hash_insert_spec`: a hook in range and in no chain becomes the head of
  the chain of its hash's bucket; the other chains and all stored hashes
  are unchanged (`member_insert`: the members gain exactly the hook).
- `hash_insert_unique_spec`: the hook is inserted and returned when no
  member stores its hash; otherwise a member with that hash is returned
  and both arrays are unchanged.
- `hash_erase_spec`: a member leaves its chain, the rest of the chain
  keeps its order, the hook is left unlinked (`member_erase`: the members
  lose exactly the hook).
- `hash_buckets_init_spec` (the empty set over any hook array) and
  `hash_node_init_spec` (a hook that is in no chain).
- Witnesses, evaluated by the kernel: `insert_member_stuck` (inserting a
  member links it to itself, after which a lookup in that bucket does not
  return; the precondition is needed and not checked) and
  `erase_unlinked_noop` (erasing an initialized unlinked hook changes
  nothing).

## Elsewhere

`hash_validate`, `hash_count`, `hash_find_next` and the `Ok` cases of the
safe-mode forms are in `Oak.Stdlib.IntrusiveHashWalk`; the incremental
rehash (`hash_rehash_step`, `hash_rehash_all`, `hash_split_*`) is in
`Oak.Stdlib.IntrusiveHashRehash`.
-/

namespace Oak.Stdlib.Intrusive.HashSet

open Oak.Stdlib.Intrusive
open Oak.Stdlib.Intrusive.Heap (upd upd_apply length_le_of_nodup_subset)

/-! ## Reads -/

/-- `NIL` as a number. -/
def NILn : Nat := 4294967295

/-- Stored hash of hook `i`. -/
def Hs (nodes : Array HashNode) (i : Nat) : UInt64 := (nodes.getD i default).hash

/-- Next link of hook `i`. -/
def Nx (nodes : Array HashNode) (i : Nat) : Nat := (nodes.getD i default).next.toNat

/-- Previous link of hook `i`. -/
def Pv (nodes : Array HashNode) (i : Nat) : Nat := (nodes.getD i default).prev.toNat

/-- Head of bucket `b`. -/
def Bk (buckets : Array UInt32) (b : Nat) : Nat := (buckets.getD b 0).toNat

/-- Bucket index of a hash: `hash_bucket`. -/
def ix (buckets : Array UInt32) (h : UInt64) : Nat :=
  ((h.toUInt32) &&& ((buckets.size.toUInt32) - (1 : UInt32))).toNat

theorem getD_set {α : Type} (a : Array α) (k : Nat) (v d : α) (hk : k < a.size) (j : Nat) :
    (a.setIfInBounds k v).getD j d = if j = k then v else a.getD j d := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases h : k = j
  · subst h; simp [hk]
  · have : ¬ j = k := fun e => h e.symm
    simp [h, this]

theorem Hs_set_next {nodes : Array HashNode} {k : Nat} (hk : k < nodes.size) (v : UInt32) :
    Hs (nodes.setIfInBounds k { (nodes.getD k (default : HashNode)) with next := v }) = Hs nodes := by
  funext j
  unfold Hs
  rw [getD_set _ _ _ _ hk]
  by_cases h : j = k
  · subst h; simp
  · simp [h]

theorem Nx_set_next {nodes : Array HashNode} {k : Nat} (hk : k < nodes.size) (v : UInt32) :
    Nx (nodes.setIfInBounds k { (nodes.getD k (default : HashNode)) with next := v })
      = upd (Nx nodes) k v.toNat := by
  funext j
  unfold Nx
  rw [getD_set _ _ _ _ hk]
  by_cases h : j = k
  · subst h; simp
  · simp [h]

theorem Pv_set_next {nodes : Array HashNode} {k : Nat} (hk : k < nodes.size) (v : UInt32) :
    Pv (nodes.setIfInBounds k { (nodes.getD k (default : HashNode)) with next := v }) = Pv nodes := by
  funext j
  unfold Pv
  rw [getD_set _ _ _ _ hk]
  by_cases h : j = k
  · subst h; simp
  · simp [h]

theorem Hs_set_prev {nodes : Array HashNode} {k : Nat} (hk : k < nodes.size) (v : UInt32) :
    Hs (nodes.setIfInBounds k { (nodes.getD k (default : HashNode)) with prev := v }) = Hs nodes := by
  funext j
  unfold Hs
  rw [getD_set _ _ _ _ hk]
  by_cases h : j = k
  · subst h; simp
  · simp [h]

theorem Nx_set_prev {nodes : Array HashNode} {k : Nat} (hk : k < nodes.size) (v : UInt32) :
    Nx (nodes.setIfInBounds k { (nodes.getD k (default : HashNode)) with prev := v }) = Nx nodes := by
  funext j
  unfold Nx
  rw [getD_set _ _ _ _ hk]
  by_cases h : j = k
  · subst h; simp
  · simp [h]

theorem Pv_set_prev {nodes : Array HashNode} {k : Nat} (hk : k < nodes.size) (v : UInt32) :
    Pv (nodes.setIfInBounds k { (nodes.getD k (default : HashNode)) with prev := v })
      = upd (Pv nodes) k v.toNat := by
  funext j
  unfold Pv
  rw [getD_set _ _ _ _ hk]
  by_cases h : j = k
  · subst h; simp
  · simp [h]

theorem Bk_set {buckets : Array UInt32} {b : Nat} (hb : b < buckets.size) (v : UInt32) :
    Bk (buckets.setIfInBounds b v) = upd (Bk buckets) b v.toNat := by
  funext j
  unfold Bk
  rw [getD_set _ _ _ _ hb]
  by_cases h : j = b
  · subst h; simp
  · simp [h]

theorem ix_set (buckets : Array UInt32) (b : Nat) (v : UInt32) :
    ix (buckets.setIfInBounds b v) = ix buckets := by
  funext h; simp [ix]

theorem ix_lt {buckets : Array UInt32} (h0 : 0 < buckets.size) (hs : buckets.size < 4294967296)
    (h : UInt64) : ix buckets h < buckets.size := by
  have e : buckets.size.toUInt32.toNat = buckets.size := by simp [Nat.toUInt32]; omega
  have e1 : (buckets.size.toUInt32 - (1 : UInt32)).toNat = buckets.size - 1 := by
    rw [Heap.sub1 _ (by omega), e]
  unfold ix
  rw [UInt32.toNat_and, e1]
  have := Nat.and_le_right (n := h.toUInt32.toNat) (m := buckets.size - 1)
  omega

theorem nil_iff (x : UInt32) : x = NIL ↔ x.toNat = NILn := by
  rw [← UInt32.toNat_inj]; rfl

/-! ## Chains -/

/-- The chain that starts at `x` with predecessor link `p` spells `xs` and
ends in `NIL`: every hook is in range and its `prev` link is the hook
before it. -/
def Chain (Nx Pv : Nat → Nat) (m : Nat) : Nat → Nat → List Nat → Prop
  | _, x, [] => x = NILn
  | p, x, y :: ys => x = y ∧ y < m ∧ Pv y = p ∧ Chain Nx Pv m y (Nx y) ys

theorem Chain.lt {Nx Pv : Nat → Nat} {m : Nat} : ∀ {xs : List Nat} {p x : Nat},
    Chain Nx Pv m p x xs → ∀ y ∈ xs, y < m := by
  intro xs
  induction xs with
  | nil => intro _ _ _ y hy; cases hy
  | cons z zs ih =>
    intro p x h y hy
    obtain ⟨_, hz, _, ht⟩ := h
    rcases List.mem_cons.mp hy with e | e
    · rw [e]; exact hz
    · exact ih ht y e

theorem Chain.congr {Nx Pv Nx' Pv' : Nat → Nat} {m : Nat} : ∀ {xs : List Nat} {p x : Nat},
    (∀ y ∈ xs, Nx' y = Nx y ∧ Pv' y = Pv y) → Chain Nx Pv m p x xs → Chain Nx' Pv' m p x xs := by
  intro xs
  induction xs with
  | nil => intro _ _ _ h; exact h
  | cons z zs ih =>
    intro p x hc h
    obtain ⟨hx, hz, hp, ht⟩ := h
    have hzz := hc z (by simp)
    refine ⟨hx, hz, by rw [hzz.2]; exact hp, ?_⟩
    rw [hzz.1]
    exact ih (fun y hy => hc y (by simp [hy])) ht

/-- No hook of a chain is its own predecessor, and the hooks are
distinct, when the predecessor of the first is not in the chain. -/
theorem Chain.nodup {Nx Pv : Nat → Nat} {m : Nat} : ∀ {xs : List Nat} {p x : Nat},
    Chain Nx Pv m p x xs → p ∉ xs → xs.Nodup ∧ ∀ z ∈ xs, Pv z ≠ z := by
  intro xs
  induction xs with
  | nil => intro _ _ _ _; exact ⟨List.nodup_nil, fun z hz => by cases hz⟩
  | cons y ys ih =>
    intro p x h hp
    obtain ⟨_, _, hpy, ht⟩ := h
    have hy : y ∉ ys := by
      intro c
      -- the predecessor of a later occurrence of `y` is `y` or in `ys`
      have key : ∀ {zs : List Nat} {q w : Nat}, Chain Nx Pv m q w zs → ∀ z ∈ zs,
          Pv z = q ∨ Pv z ∈ zs := by
        intro zs
        induction zs with
        | nil => intro _ _ _ z hz; cases hz
        | cons a as ih2 =>
          intro q w hh z hz
          obtain ⟨_, _, hqa, hta⟩ := hh
          rcases List.mem_cons.mp hz with e | e
          · left; rw [e]; exact hqa
          · right
            rcases ih2 hta z e with e2 | e2
            · rw [e2]; simp
            · simp [e2]
      rcases key ht y c with e | e
      · rw [hpy] at e; exact hp (by rw [e]; simp)
      · rw [hpy] at e; exact hp (by simp [e])
    obtain ⟨nd, self⟩ := ih ht hy
    refine ⟨List.nodup_cons.mpr ⟨hy, nd⟩, ?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with e | e
    · rw [e, hpy]; intro c; exact hp (by rw [c]; simp)
    · exact self z e

/-- A chain that starts at `NIL` is empty; one that starts at a hook has
that hook first. -/
theorem Chain.head_nil {Nx Pv : Nat → Nat} {m p : Nat} {xs : List Nat} (hm : m ≤ NILn)
    (h : Chain Nx Pv m p NILn xs) : xs = [] := by
  cases xs with
  | nil => rfl
  | cons y ys => obtain ⟨e, hy, _, _⟩ := h; omega

theorem Chain.head_ne {Nx Pv : Nat → Nat} {m p x : Nat} {xs : List Nat}
    (h : Chain Nx Pv m p x xs) (hx : x ≠ NILn) : ∃ ys, xs = x :: ys := by
  cases xs with
  | nil => exact absurd h hx
  | cons y ys => obtain ⟨e, _, _, _⟩ := h; exact ⟨ys, by rw [e]⟩

/-! ## The invariant -/

/-- The invariant of the chained hash set, with the chain of every bucket
as the abstract value: the bucket array is nonempty, the chain of bucket
`b` spells `ch b` (in range, `NIL`-terminated, `prev` the inverse of
`next` with `NIL` at the head), and every hook of it has a hash whose
bucket index is `b`. -/
structure Table (buckets : Array UInt32) (nodes : Array HashNode) (ch : Nat → List Nat) : Prop where
  bpos : 0 < buckets.size
  bsz : buckets.size < 4294967296
  nsz : nodes.size < 4294967296
  chain : ∀ b, b < buckets.size →
    Chain (Nx nodes) (Pv nodes) nodes.size NILn (Bk buckets b) (ch b)
  home : ∀ b, b < buckets.size → ∀ x ∈ ch b, ix buckets (Hs nodes x) = b
  out : ∀ b, buckets.size ≤ b → ch b = []

theorem Table.mem {buckets : Array UInt32} {nodes : Array HashNode} {ch : Nat → List Nat}
    (t : Table buckets nodes ch) {x b : Nat} (hx : x ∈ ch b) :
    b < buckets.size ∧ ix buckets (Hs nodes x) = b ∧ x < nodes.size := by
  have hb : b < buckets.size := by
    apply Classical.byContradiction
    intro c
    rw [t.out b (by omega)] at hx
    cases hx
  exact ⟨hb, t.home b hb x hx, (t.chain b hb).lt x hx⟩

theorem Table.nil_not_mem {buckets : Array UInt32} {nodes : Array HashNode} {ch : Nat → List Nat}
    (t : Table buckets nodes ch) (b : Nat) : NILn ∉ ch b := by
  intro c
  have := (t.mem c).2.2
  have := t.nsz
  unfold NILn at *
  omega

/-- The hooks of a chain are distinct and none is unlinked. -/
theorem Table.nodup {buckets : Array UInt32} {nodes : Array HashNode} {ch : Nat → List Nat}
    (t : Table buckets nodes ch) (b : Nat) : (ch b).Nodup ∧ ∀ z ∈ ch b, Pv nodes z ≠ z := by
  by_cases hb : b < buckets.size
  · exact (t.chain b hb).nodup (t.nil_not_mem b)
  · rw [t.out b (by omega)]
    exact ⟨List.nodup_nil, fun z hz => by cases hz⟩

/-- A hook in the unlinked state is in no chain. -/
theorem Table.unlinked {buckets : Array UInt32} {nodes : Array HashNode} {ch : Nat → List Nat}
    (t : Table buckets nodes ch) {i : Nat} (hi : Pv nodes i = i) (b : Nat) : i ∉ ch b :=
  fun c => (t.nodup b).2 i c hi

theorem Table.length_le {buckets : Array UInt32} {nodes : Array HashNode} {ch : Nat → List Nat}
    (t : Table buckets nodes ch) (b : Nat) : (ch b).length ≤ nodes.size := by
  have := length_le_of_nodup_subset (A := ch b) (B := List.range nodes.size) (t.nodup b).1
    (fun a ha => List.mem_range.mpr (t.mem ha).2.2)
  simpa using this

/-- Hooks of different chains are different. -/
theorem Table.disjoint {buckets : Array UInt32} {nodes : Array HashNode} {ch : Nat → List Nat}
    (t : Table buckets nodes ch) {b b' x : Nat} (hx : x ∈ ch b) (hx' : x ∈ ch b') : b = b' := by
  rw [← (t.mem hx).2.1, ← (t.mem hx').2.1]

/-! ## `hash_find` -/

theorem find_loop (nodes : Array HashNode) (hash : UInt64) :
    ∀ (xs : List Nat) (p : Nat) (x : UInt32) (fuel : Nat),
    Chain (Nx nodes) (Pv nodes) nodes.size p x.toNat xs → nodes.size < 4294967296 →
    xs.length < fuel →
    ∃ r, hash_find.loop1 nodes hash x fuel = some r ∧
      ((r = NIL ∧ ∀ y ∈ xs, Hs nodes y ≠ hash) ∨ (r.toNat ∈ xs ∧ Hs nodes r.toNat = hash)) := by
  intro xs
  induction xs with
  | nil =>
    intro p x fuel h _ hf
    cases fuel with
    | zero => simp at hf
    | succ fuel =>
      have hx : x = NIL := (nil_iff x).mpr h
      rw [hash_find.loop1, if_neg (by simp [hx])]
      exact ⟨x, rfl, Or.inl ⟨hx, fun y hy => by cases hy⟩⟩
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
        exact ⟨x, rfl, Or.inr ⟨by simp, hh⟩⟩
      · rw [if_pos (by simp only [Bool.and_eq_true, bne_iff_ne]; exact ⟨hx, hh⟩)]
        dsimp only
        obtain ⟨r, e, hr⟩ := ih x.toNat (nodes.getD x.toNat (default : HashNode)).next fuel ht hn
          (by simpa using hf)
        refine ⟨r, e, ?_⟩
        rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left
          refine ⟨h1, ?_⟩
          intro z hz
          rcases List.mem_cons.mp hz with e | e
          · rw [e]; exact hh
          · exact h2 z e
        · right
          exact ⟨by simp [h1], h2⟩

/-- `hash_find` returns a hook of the set with the hash exactly when one
exists (the first in its chain), and `NIL` otherwise; nothing changes. -/
theorem hash_find_spec {buckets : Array UInt32} {nodes : Array HashNode} {ch : Nat → List Nat}
    (t : Table buckets nodes ch) (hash : UInt64) {fuel : Nat} (hf : nodes.size < fuel) :
    ∃ r, hash_find buckets nodes hash fuel = some (r, buckets, nodes) ∧
      ((r = NIL ∧ ∀ b, ∀ y ∈ ch b, Hs nodes y ≠ hash) ∨
        (r.toNat ∈ ch (ix buckets hash) ∧ Hs nodes r.toNat = hash)) := by
  have hb := ix_lt t.bpos t.bsz hash
  have hl := t.length_le (ix buckets hash)
  obtain ⟨r, e, hr⟩ := find_loop nodes hash (ch (ix buckets hash)) NILn
    (buckets.getD (ix buckets hash) (0 : UInt32)) fuel (t.chain _ hb) t.nsz (by omega)
  refine ⟨r, ?_, ?_⟩
  · unfold hash_find hash_bucket
    simp only [bind, Option.bind, pure]
    have e' : hash_find.loop1 nodes hash (buckets.getD
        ((hash.toUInt32) &&& ((buckets.size.toUInt32) - (1 : UInt32))).toNat (0 : UInt32)) fuel
        = some r := e
    rw [e']
  · rcases hr with ⟨h1, h2⟩ | h
    · left
      refine ⟨h1, ?_⟩
      intro b y hy c
      have hm := (t.mem hy).2.1
      rw [c] at hm
      rw [← hm] at hy
      exact h2 y hy c
    · exact Or.inr h

/-! ## `hash_insert` -/

/-- Linking `i` at the head of bucket `b0`, on the link functions. -/
theorem insert_chain {Nx Pv B : Nat → Nat} {m n i b0 : Nat} {ch : Nat → List Nat}
    (chain : ∀ b, b < n → Chain Nx Pv m NILn (B b) (ch b))
    (disj : ∀ b b' x, x ∈ ch b → x ∈ ch b' → b = b') (hm : m ≤ NILn) (hi : i < m)
    (hout : ∀ b, i ∉ ch b) (hb0 : b0 < n) :
    ∀ b, b < n →
      Chain (upd Nx i (B b0))
        (if B b0 = NILn then upd Pv i NILn else upd (upd Pv i NILn) (B b0) i) m NILn
        (upd B b0 i b) (upd ch b0 (i :: ch b0) b) := by
  intro b hb
  have c0 := chain b0 hb0
  by_cases hbb : b = b0
  · subst hbb
    simp only [upd_apply, ↓reduceIte]
    by_cases hh : B b = NILn
    · rw [hh] at c0
      have he := c0.head_nil hm
      rw [he, if_pos hh, hh]
      exact ⟨rfl, hi, by simp, by simp [Chain]⟩
    · obtain ⟨rest, he⟩ := c0.head_ne hh
      rw [he] at c0
      obtain ⟨_, hlt, _, ht⟩ := c0
      have hnd := (chain b hb).nodup (by
        intro c
        have := (chain b hb).lt _ c
        omega)
      rw [he] at hnd
      have hih : i ≠ B b := by
        intro c; exact hout b (by rw [he, c]; simp)
      have hhi : B b ≠ i := fun c => hih c.symm
      rw [he, if_neg hh]
      refine ⟨rfl, hi, by simp [hih], ?_⟩
      simp only [upd_apply, ↓reduceIte]
      refine ⟨rfl, hlt, by simp, ?_⟩
      simp only [upd_apply, hhi, ↓reduceIte]
      refine Chain.congr ?_ ht
      intro y hy
      have hyi : y ≠ i := by
        intro c; exact hout b (by rw [he, ← c]; simp [hy])
      have hyh : y ≠ B b := by
        intro c
        have := (List.nodup_cons.mp hnd.1).1
        exact this (by rw [← c]; exact hy)
      simp [hyi, hyh]
  · simp only [upd_apply, hbb, ↓reduceIte]
    refine Chain.congr ?_ (chain b hb)
    intro y hy
    have hyi : y ≠ i := fun c => hout b (by rw [← c]; exact hy)
    by_cases hh : B b0 = NILn
    · rw [if_pos hh]; simp [hyi]
    · obtain ⟨rest, he⟩ := c0.head_ne hh
      have hyh : y ≠ B b0 := by
        intro c
        exact hbb (disj b b0 y hy (by rw [he, c]; simp))
      rw [if_neg hh]; simp [hyi, hyh]

theorem ix_congr {a b : Array UInt32} (h : a.size = b.size) : ix a = ix b := by
  funext x; simp [ix, h]

/-- `hash_insert` as updates of the read functions. -/
theorem hash_insert_eq (buckets : Array UInt32) (nodes : Array HashNode) (i : UInt32) (fuel : Nat)
    (hi : i.toNat < nodes.size) (hb : ix buckets (Hs nodes i.toNat) < buckets.size)
    (hhead : Bk buckets (ix buckets (Hs nodes i.toNat)) ≠ NILn →
      Bk buckets (ix buckets (Hs nodes i.toNat)) < nodes.size) :
    ∃ buckets' nodes', hash_insert buckets nodes i fuel = some ((), buckets', nodes') ∧
      Hs nodes' = Hs nodes ∧
      Nx nodes' = upd (Nx nodes) i.toNat (Bk buckets (ix buckets (Hs nodes i.toNat))) ∧
      Pv nodes' = (if Bk buckets (ix buckets (Hs nodes i.toNat)) = NILn then
          upd (Pv nodes) i.toNat NILn
        else upd (upd (Pv nodes) i.toNat NILn) (Bk buckets (ix buckets (Hs nodes i.toNat))) i.toNat) ∧
      Bk buckets' = upd (Bk buckets) (ix buckets (Hs nodes i.toNat)) i.toNat ∧
      buckets'.size = buckets.size ∧ nodes'.size = nodes.size := by
  unfold hash_insert hash_bucket
  simp only [bind, Option.bind, pure]
  have hi1 : i.toNat < (nodes.setIfInBounds i.toNat { (nodes.getD i.toNat (default : HashNode)) with
      next := buckets.getD (((nodes.getD i.toNat (default : HashNode)).hash.toUInt32) &&&
        ((buckets.size.toUInt32) - (1 : UInt32))).toNat (0 : UInt32) }).size := by
    simpa using hi
  by_cases hh : buckets.getD (((nodes.getD i.toNat (default : HashNode)).hash.toUInt32) &&&
      ((buckets.size.toUInt32) - (1 : UInt32))).toNat (0 : UInt32) = NIL
  · have hh' : Bk buckets (ix buckets (Hs nodes i.toNat)) = NILn := (nil_iff _).mp hh
    rw [if_neg (by rw [bne_iff_ne]; exact fun c => c hh), if_pos hh']
    refine ⟨_, _, rfl, ?_, ?_, ?_, ?_, by simp, by simp⟩
    · exact (Hs_set_prev hi1 NIL).trans (Hs_set_next hi _)
    · exact (Nx_set_prev hi1 NIL).trans (Nx_set_next hi _)
    · exact (Pv_set_prev hi1 NIL).trans (by rw [Pv_set_next hi]; rfl)
    · exact Bk_set hb i
  · have hh' : Bk buckets (ix buckets (Hs nodes i.toNat)) ≠ NILn := fun c => hh ((nil_iff _).mpr c)
    rw [if_pos (by rw [bne_iff_ne]; exact hh), if_neg hh']
    have hh2 := hhead hh'
    refine ⟨_, _, rfl, ?_, ?_, ?_, ?_, by simp, by simp⟩
    · exact (Hs_set_prev (by rw [Array.size_setIfInBounds, Array.size_setIfInBounds]; exact hh2) i).trans
        ((Hs_set_prev hi1 NIL).trans (Hs_set_next hi _))
    · exact (Nx_set_prev (by rw [Array.size_setIfInBounds, Array.size_setIfInBounds]; exact hh2) i).trans
        ((Nx_set_prev hi1 NIL).trans (Nx_set_next hi _))
    · exact (Pv_set_prev (by rw [Array.size_setIfInBounds, Array.size_setIfInBounds]; exact hh2) i).trans
        (by rw [Pv_set_prev hi1 NIL, Pv_set_next hi]; rfl)
    · exact Bk_set hb i

/-- `hash_insert` of a hook that is in range and in no chain: it becomes
the head of the chain of its hash's bucket; the other chains and every
stored hash are unchanged. -/
theorem hash_insert_spec {buckets : Array UInt32} {nodes : Array HashNode} {ch : Nat → List Nat}
    {i : UInt32} (t : Table buckets nodes ch) (hi : i.toNat < nodes.size)
    (hout : ∀ b, i.toNat ∉ ch b) (fuel : Nat) :
    ∃ buckets' nodes', hash_insert buckets nodes i fuel = some ((), buckets', nodes') ∧
      Table buckets' nodes' (upd ch (ix buckets (Hs nodes i.toNat))
        (i.toNat :: ch (ix buckets (Hs nodes i.toNat)))) ∧
      Hs nodes' = Hs nodes ∧ buckets'.size = buckets.size ∧ nodes'.size = nodes.size := by
  have hb0 := ix_lt t.bpos t.bsz (Hs nodes i.toNat)
  have hm : nodes.size ≤ NILn := by have := t.nsz; unfold NILn; omega
  have hpure := insert_chain (n := buckets.size) (i := i.toNat)
    (b0 := ix buckets (Hs nodes i.toNat)) t.chain (fun b b' x hx hx' => t.disjoint hx hx') hm hi
    hout hb0
  have hhead : Bk buckets (ix buckets (Hs nodes i.toNat)) ≠ NILn →
      Bk buckets (ix buckets (Hs nodes i.toNat)) < nodes.size := by
    intro c
    obtain ⟨rest, he⟩ := (t.chain _ hb0).head_ne c
    exact (t.chain _ hb0).lt _ (by rw [he]; simp)
  obtain ⟨b', n', e, eH, eN, eP, eB, sb, sn⟩ := hash_insert_eq buckets nodes i fuel hi hb0 hhead
  refine ⟨b', n', e, ⟨by rw [sb]; exact t.bpos, by rw [sb]; exact t.bsz, by rw [sn]; exact t.nsz,
    ?_, ?_, ?_⟩, eH, sb, sn⟩
  · intro b hb
    rw [eN, eP, eB, sn]
    exact hpure b (by rw [← sb]; exact hb)
  · intro b hb x hx
    rw [eH, ix_congr sb]
    rw [sb] at hb
    by_cases hbb : b = ix buckets (Hs nodes i.toNat)
    · simp only [upd_apply, hbb, ↓reduceIte] at hx
      rcases List.mem_cons.mp hx with e1 | e1
      · rw [e1, hbb]
      · rw [hbb]; exact t.home _ hb0 x e1
    · simp only [upd_apply, hbb, ↓reduceIte] at hx
      exact t.home b hb x hx
  · intro b hb
    rw [sb] at hb
    have : b ≠ ix buckets (Hs nodes i.toNat) := by omega
    simp only [upd_apply, this, ↓reduceIte]
    exact t.out b hb

/-- `hash_insert_unique` of a hook that is in range and in no chain: if no
hook of the set has its hash it is inserted and returned; otherwise a hook
of the set with that hash is returned and nothing changes. -/
theorem hash_insert_unique_spec {buckets : Array UInt32} {nodes : Array HashNode}
    {ch : Nat → List Nat} {i : UInt32} (t : Table buckets nodes ch) (hi : i.toNat < nodes.size)
    (hout : ∀ b, i.toNat ∉ ch b) {fuel : Nat} (hf : nodes.size < fuel) :
    ∃ r buckets' nodes', hash_insert_unique buckets nodes i fuel = some (r, buckets', nodes') ∧
      ((r = i ∧ (∀ b, ∀ y ∈ ch b, Hs nodes y ≠ Hs nodes i.toNat) ∧
          Table buckets' nodes' (upd ch (ix buckets (Hs nodes i.toNat))
            (i.toNat :: ch (ix buckets (Hs nodes i.toNat)))) ∧
          Hs nodes' = Hs nodes ∧ buckets'.size = buckets.size ∧ nodes'.size = nodes.size) ∨
        (r.toNat ∈ ch (ix buckets (Hs nodes i.toNat)) ∧ Hs nodes r.toNat = Hs nodes i.toNat ∧
          buckets' = buckets ∧ nodes' = nodes)) := by
  obtain ⟨r, e, hr⟩ := hash_find_spec t (Hs nodes i.toNat) hf
  have e' : hash_find buckets nodes (nodes.getD i.toNat (default : HashNode)).hash fuel
      = some (r, buckets, nodes) := e
  unfold hash_insert_unique
  simp only [e', bind, Option.bind, pure]
  rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [if_neg (by rw [bne_iff_ne]; exact fun c => c h1)]
    obtain ⟨b', n', e2, tt, eH, sb, sn⟩ := hash_insert_spec t hi hout fuel
    simp only [e2]
    exact ⟨_, _, _, rfl, Or.inl ⟨rfl, h2, tt, eH, sb, sn⟩⟩
  · have hne : r ≠ NIL := by
      intro c
      have := (t.mem h1).2.2
      have hh := (nil_iff r).mp c
      have := t.nsz
      unfold NILn at hh
      omega
    rw [if_pos (by rw [bne_iff_ne]; exact hne)]
    exact ⟨_, _, _, rfl, Or.inr ⟨h1, h2, rfl, rfl⟩⟩

/-! ## `hash_erase` -/

/-- The part of a chain after a hook is the chain from its `next` link. -/
theorem Chain.suffix {Nx Pv : Nat → Nat} {m i : Nat} {post : List Nat} :
    ∀ {pre : List Nat} {p x : Nat}, Chain Nx Pv m p x (pre ++ i :: post) →
    Chain Nx Pv m i (Nx i) post := by
  intro pre
  induction pre with
  | nil => intro p x h; exact h.2.2.2
  | cons y ys ih => intro p x h; exact ih h.2.2.2

/-- The `prev` link of a hook of a chain is the predecessor link of the
chain when the hook is first, and a hook before it otherwise. -/
theorem Chain.prev_at {Nx Pv : Nat → Nat} {m i : Nat} {post : List Nat} :
    ∀ {pre : List Nat} {p x : Nat}, Chain Nx Pv m p x (pre ++ i :: post) →
    (pre = [] ∧ Pv i = p) ∨ (pre ≠ [] ∧ Pv i ∈ pre) := by
  intro pre
  induction pre with
  | nil => intro p x h; exact Or.inl ⟨rfl, h.2.2.1⟩
  | cons y ys ih =>
    intro p x h
    right
    refine ⟨by simp, ?_⟩
    rcases ih h.2.2.2 with ⟨_, e⟩ | ⟨_, e⟩
    · rw [e]; simp
    · simp [e]

/-- Unlinking `i` from a chain, on the link functions: the `next` link of
its predecessor and the `prev` link of its successor are redirected. -/
theorem erase_seg {Nx Pv : Nat → Nat} {m i : Nat} {post : List Nat}
    (hN : Nx i = NILn ∨ Nx i ∈ post) :
    ∀ (pre : List Nat) (p x : Nat), Chain Nx Pv m p x (pre ++ i :: post) →
    (pre ++ i :: post).Nodup → p ∉ pre ++ i :: post → NILn ∉ pre ++ i :: post →
    Chain (if Pv i = NILn then Nx else upd Nx (Pv i) (Nx i))
      (upd (if Nx i = NILn then Pv else upd Pv (Nx i) (Pv i)) i i) m p
      (if pre = [] then Nx i else x) (pre ++ post) := by
  intro pre
  induction pre with
  | nil =>
    intro p x h nd hp hnil
    obtain ⟨_, _, hpi, ht⟩ := h
    simp only [List.nil_append, ↓reduceIte]
    simp only [List.nil_append] at nd hp hnil
    have ndc := List.nodup_cons.mp nd
    cases post with
    | nil => exact ht
    | cons z zs =>
      obtain ⟨hz, hzm, hpz, ht2⟩ := ht
      have hzi : z ≠ i := fun c => ndc.1 (by rw [c]; simp)
      have hzn : z ≠ NILn := fun c => hnil (by rw [← c]; simp)
      have hzp : z ≠ p := fun c => hp (by rw [← c]; simp)
      have ndz := List.nodup_cons.mp ndc.2
      refine ⟨hz, hzm, ?_, ?_⟩
      · rw [hz]; simp [hzi, hzn, hpi]
      · have e : (if Pv i = NILn then Nx else upd Nx (Pv i) (Nx i)) z = Nx z := by
          by_cases c : Pv i = NILn
          · simp [c]
          · rw [hpi] at c ⊢; simp [c, hzp]
        rw [e]
        refine Chain.congr ?_ ht2
        intro y hy
        have hyi : y ≠ i := fun c => ndc.1 (by rw [← c]; simp [hy])
        have hyz : y ≠ z := fun c => ndz.1 (by rw [← c]; exact hy)
        have hyp : y ≠ p := fun c => hp (by rw [← c]; simp [hy])
        constructor
        · by_cases c : Pv i = NILn
          · simp [c]
          · rw [hpi] at c ⊢; simp [c, hyp]
        · rw [hz]; simp [hyi, hyz, hzn]
  | cons y ys ih =>
    intro p x h nd hp hnil
    obtain ⟨hx, hym, hpy, ht⟩ := h
    simp only [List.cons_append] at nd hp hnil
    have ndc := List.nodup_cons.mp nd
    have hyi : y ≠ i := fun c => ndc.1 (by rw [c]; simp)
    have hyn : y ≠ NILn := fun c => hnil (by rw [← c]; simp)
    have hyN : Nx i = NILn ∨ y ≠ Nx i := by
      rcases hN with c | c
      · exact Or.inl c
      · right; intro e; exact ndc.1 (by rw [e]; simp [c])
    have ih' := ih y (Nx y) ht ndc.2 ndc.1 (fun c => hnil (by simp [c]))
    have hne : ¬ (y :: ys = []) := by simp
    simp only [List.cons_append, hne, ↓reduceIte]
    refine ⟨hx, hym, ?_, ?_⟩
    · rcases hyN with c | c
      · simp [c, hyi, hpy]
      · by_cases c2 : Nx i = NILn
        · simp [c2, hyi, hpy]
        · simp [c2, hyi, c, hpy]
    · have e : (if Pv i = NILn then Nx else upd Nx (Pv i) (Nx i)) y
          = if ys = [] then Nx i else Nx y := by
        rcases ht.prev_at with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · have : ¬ Pv i = NILn := by rw [e2]; exact hyn
          rw [if_neg this, if_pos e1, e2]; simp
        · have hyp : y ≠ Pv i := fun c => ndc.1 (by rw [c]; simp [e2])
          rw [if_neg e1]
          by_cases c : Pv i = NILn
          · simp [c]
          · simp [c, hyp]
      rw [e]
      exact ih'

/-- `hash_erase` as updates of the read functions. -/
theorem hash_erase_eq (buckets : Array UInt32) (nodes : Array HashNode) (i : UInt32) (fuel : Nat)
    (hi : i.toNat < nodes.size) (hb : ix buckets (Hs nodes i.toNat) < buckets.size)
    (hp : Pv nodes i.toNat ≠ NILn → Pv nodes i.toNat < nodes.size)
    (hn : Nx nodes i.toNat ≠ NILn → Nx nodes i.toNat < nodes.size) :
    ∃ buckets' nodes', hash_erase buckets nodes i fuel = some ((), buckets', nodes') ∧
      Hs nodes' = Hs nodes ∧
      Nx nodes' = (if Pv nodes i.toNat = NILn then Nx nodes
        else upd (Nx nodes) (Pv nodes i.toNat) (Nx nodes i.toNat)) ∧
      Pv nodes' = upd (if Nx nodes i.toNat = NILn then Pv nodes
        else upd (Pv nodes) (Nx nodes i.toNat) (Pv nodes i.toNat)) i.toNat i.toNat ∧
      Bk buckets' = (if Pv nodes i.toNat = NILn then
        upd (Bk buckets) (ix buckets (Hs nodes i.toNat)) (Nx nodes i.toNat) else Bk buckets) ∧
      buckets'.size = buckets.size ∧ nodes'.size = nodes.size := by
  unfold hash_erase hash_bucket
  dsimp only
  by_cases c1 : (nodes.getD i.toNat (default : HashNode)).prev = NIL
  · have c1' : Pv nodes i.toNat = NILn := (nil_iff _).mp c1
    have k1 : ((nodes.getD i.toNat (default : HashNode)).prev == NIL) = true := by
      rw [beq_iff_eq]; exact c1
    rw [if_pos k1, if_pos c1', if_pos c1']
    simp only [bind, Option.bind, pure]
    by_cases c2 : (nodes.getD i.toNat (default : HashNode)).next = NIL
    · have c2' : Nx nodes i.toNat = NILn := (nil_iff _).mp c2
      have k2 : ¬ ((nodes.getD i.toNat (default : HashNode)).next != NIL) = true := by
        rw [bne_iff_ne]; exact fun c => c c2
      rw [if_neg k2, if_pos c2']
      refine ⟨_, _, rfl, ?_, ?_, ?_, ?_, by simp, by simp⟩
      · exact Hs_set_prev hi i
      · exact Nx_set_prev hi i
      · exact Pv_set_prev hi i
      · exact Bk_set hb _
    · have c2' : Nx nodes i.toNat ≠ NILn := fun c => c2 ((nil_iff _).mpr c)
      have hn' := hn c2'
      have k2 : ((nodes.getD i.toNat (default : HashNode)).next != NIL) = true := by
        rw [bne_iff_ne]; exact c2
      rw [if_pos k2, if_neg c2']
      refine ⟨_, _, rfl, ?_, ?_, ?_, ?_, by simp, by simp⟩
      · exact (Hs_set_prev (by rw [Array.size_setIfInBounds]; exact hi) i).trans (Hs_set_prev hn' _)
      · exact (Nx_set_prev (by rw [Array.size_setIfInBounds]; exact hi) i).trans (Nx_set_prev hn' _)
      · exact (Pv_set_prev (by rw [Array.size_setIfInBounds]; exact hi) i).trans
          (congrArg (fun f => upd f i.toNat i.toNat) (Pv_set_prev hn' _))
      · exact Bk_set hb _
  · have c1' : Pv nodes i.toNat ≠ NILn := fun c => c1 ((nil_iff _).mpr c)
    have hp' := hp c1'
    have k1 : ¬ ((nodes.getD i.toNat (default : HashNode)).prev == NIL) = true := by
      rw [beq_iff_eq]; exact c1
    rw [if_neg k1, if_neg c1', if_neg c1']
    simp only [bind, Option.bind, pure]
    by_cases c2 : (nodes.getD i.toNat (default : HashNode)).next = NIL
    · have c2' : Nx nodes i.toNat = NILn := (nil_iff _).mp c2
      have k2 : ¬ ((nodes.getD i.toNat (default : HashNode)).next != NIL) = true := by
        rw [bne_iff_ne]; exact fun c => c c2
      rw [if_neg k2, if_pos c2']
      refine ⟨_, _, rfl, ?_, ?_, ?_, rfl, rfl, by simp⟩
      · exact (Hs_set_prev (by rw [Array.size_setIfInBounds]; exact hi) i).trans (Hs_set_next hp' _)
      · exact (Nx_set_prev (by rw [Array.size_setIfInBounds]; exact hi) i).trans
          (Nx_set_next hp' _)
      · exact (Pv_set_prev (by rw [Array.size_setIfInBounds]; exact hi) i).trans
          (congrArg (fun f => upd f i.toNat i.toNat) (Pv_set_next hp' _))
    · have c2' : Nx nodes i.toNat ≠ NILn := fun c => c2 ((nil_iff _).mpr c)
      have hn' := hn c2'
      have k2 : ((nodes.getD i.toNat (default : HashNode)).next != NIL) = true := by
        rw [bne_iff_ne]; exact c2
      rw [if_pos k2, if_neg c2']
      refine ⟨_, _, rfl, ?_, ?_, ?_, rfl, rfl, by simp⟩
      · exact (Hs_set_prev (by rw [Array.size_setIfInBounds, Array.size_setIfInBounds]; exact hi)
          i).trans ((Hs_set_prev (by rw [Array.size_setIfInBounds]; exact hn') _).trans
            (Hs_set_next hp' _))
      · exact (Nx_set_prev (by rw [Array.size_setIfInBounds, Array.size_setIfInBounds]; exact hi)
          i).trans ((Nx_set_prev (by rw [Array.size_setIfInBounds]; exact hn') _).trans
            (Nx_set_next hp' _))
      · exact (Pv_set_prev (by rw [Array.size_setIfInBounds, Array.size_setIfInBounds]; exact hi)
          i).trans (congrArg (fun f => upd f i.toNat i.toNat)
            ((Pv_set_prev (by rw [Array.size_setIfInBounds]; exact hn') _).trans
              (congrArg (fun f => upd f (Nx nodes i.toNat) (Pv nodes i.toNat))
                (Pv_set_next hp' _))))

/-- `hash_erase` of a hook of the set: it leaves its chain, the other
hooks of the chain keep their order, the other chains and every stored
hash are unchanged, and the hook is left in the unlinked state. -/
theorem hash_erase_spec {buckets : Array UInt32} {nodes : Array HashNode} {ch : Nat → List Nat}
    {i : UInt32} {b0 : Nat} (t : Table buckets nodes ch) (hin : i.toNat ∈ ch b0) (fuel : Nat) :
    ∃ buckets' nodes' pre post, hash_erase buckets nodes i fuel = some ((), buckets', nodes') ∧
      ch b0 = pre ++ i.toNat :: post ∧
      Table buckets' nodes' (upd ch b0 (pre ++ post)) ∧
      Hs nodes' = Hs nodes ∧ Pv nodes' i.toNat = i.toNat ∧
      buckets'.size = buckets.size ∧ nodes'.size = nodes.size := by
  obtain ⟨hb0, hix, hi⟩ := t.mem hin
  obtain ⟨pre, post, he⟩ := List.append_of_mem hin
  have c0 := t.chain b0 hb0
  have nd := t.nodup b0
  have hnil := t.nil_not_mem b0
  rw [he] at c0 nd hnil
  have suf := c0.suffix
  have hN : Nx nodes i.toNat = NILn ∨ Nx nodes i.toNat ∈ post := by
    cases post with
    | nil => exact Or.inl suf
    | cons z zs => right; rw [suf.1]; simp
  have hP := c0.prev_at
  have memb : ∀ y, y ∈ pre ∨ y ∈ post → y ∈ ch b0 := by
    intro y hy
    rw [he]
    rcases hy with c | c
    · simp [c]
    · simp [c]
  have hp : Pv nodes i.toNat ≠ NILn → Pv nodes i.toNat < nodes.size := by
    intro c
    rcases hP with ⟨_, e⟩ | ⟨_, e⟩
    · exact absurd e c
    · exact (t.mem (memb _ (Or.inl e))).2.2
  have hn : Nx nodes i.toNat ≠ NILn → Nx nodes i.toNat < nodes.size := by
    intro c
    rcases hN with e | e
    · exact absurd e c
    · exact (t.mem (memb _ (Or.inr e))).2.2
  obtain ⟨b', n', e, eH, eN, eP, eB, sb, sn⟩ := hash_erase_eq buckets nodes i fuel hi
    (by rw [hix]; exact hb0) hp hn
  rw [hix] at eB
  have seg := erase_seg hN pre NILn (Bk buckets b0) c0 nd.1 hnil hnil
  refine ⟨b', n', pre, post, e, he, ⟨by rw [sb]; exact t.bpos, by rw [sb]; exact t.bsz,
    by rw [sn]; exact t.nsz, ?_, ?_, ?_⟩, eH, by rw [eP]; simp, sb, sn⟩
  · intro b hb
    rw [sb] at hb
    rw [eN, eP, eB, sn]
    by_cases hbb : b = b0
    · subst hbb
      simp only [upd_apply, ↓reduceIte]
      have ehead : (if Pv nodes i.toNat = NILn then upd (Bk buckets) b (Nx nodes i.toNat)
          else Bk buckets) b = if pre = [] then Nx nodes i.toNat else Bk buckets b := by
        rcases hP with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · rw [if_pos e2, if_pos e1]; simp
        · have : Pv nodes i.toNat ≠ NILn := fun c => hnil (by rw [← c]; simp [e2])
          rw [if_neg this, if_neg e1]
      rw [ehead]
      exact seg
    · simp only [upd_apply, hbb, ↓reduceIte]
      have ehead : (if Pv nodes i.toNat = NILn then upd (Bk buckets) b0 (Nx nodes i.toNat)
          else Bk buckets) b = Bk buckets b := by
        by_cases c : Pv nodes i.toNat = NILn
        · simp [c, hbb]
        · simp [c]
      rw [ehead]
      refine Chain.congr ?_ (t.chain b hb)
      intro y hy
      have hyi : y ≠ i.toNat := fun c => hbb (t.disjoint hy (by rw [c]; exact hin))
      constructor
      · by_cases c : Pv nodes i.toNat = NILn
        · simp [c]
        · have : y ≠ Pv nodes i.toNat := by
            intro c2
            rcases hP with ⟨_, e2⟩ | ⟨_, e2⟩
            · exact c e2
            · exact hbb (t.disjoint hy (by rw [c2]; exact memb _ (Or.inl e2)))
          simp [c, this]
      · by_cases c : Nx nodes i.toNat = NILn
        · simp [c, hyi]
        · have : y ≠ Nx nodes i.toNat := by
            intro c2
            rcases hN with e2 | e2
            · exact c e2
            · exact hbb (t.disjoint hy (by rw [c2]; exact memb _ (Or.inr e2)))
          simp [c, this, hyi]
  · intro b hb x hx
    rw [sb] at hb
    rw [eH, ix_congr sb]
    by_cases hbb : b = b0
    · simp only [upd_apply, hbb, ↓reduceIte] at hx
      rw [hbb]
      exact t.home b0 hb0 x (memb x (List.mem_append.mp hx))
    · simp only [upd_apply, hbb, ↓reduceIte] at hx
      exact t.home b hb x hx
  · intro b hb
    rw [sb] at hb
    have : b ≠ b0 := by omega
    simp only [upd_apply, this, ↓reduceIte]
    exact t.out b hb

/-! ## The set of members -/

/-- The set the chains denote. -/
def Member (ch : Nat → List Nat) (x : Nat) : Prop := ∃ b, x ∈ ch b

/-- Insertion adds exactly the hook. -/
theorem member_insert (ch : Nat → List Nat) (b0 i x : Nat) :
    Member (upd ch b0 (i :: ch b0)) x ↔ x = i ∨ Member ch x := by
  constructor
  · rintro ⟨b, hb⟩
    by_cases hbb : b = b0
    · simp only [upd_apply, hbb, ↓reduceIte] at hb
      rcases List.mem_cons.mp hb with e | e
      · exact Or.inl e
      · exact Or.inr ⟨b0, e⟩
    · simp only [upd_apply, hbb, ↓reduceIte] at hb
      exact Or.inr ⟨b, hb⟩
  · rintro (e | ⟨b, hb⟩)
    · exact ⟨b0, by simp [e]⟩
    · by_cases hbb : b = b0
      · exact ⟨b0, by rw [hbb] at hb; simp [hb]⟩
      · exact ⟨b, by simp [hbb, hb]⟩

/-- Erasure removes exactly the hook. -/
theorem member_erase {buckets : Array UInt32} {nodes : Array HashNode} {ch : Nat → List Nat}
    (t : Table buckets nodes ch) {b0 i : Nat} {pre post : List Nat}
    (he : ch b0 = pre ++ i :: post) (x : Nat) :
    Member (upd ch b0 (pre ++ post)) x ↔ x ≠ i ∧ Member ch x := by
  have nd := (t.nodup b0).1
  rw [he] at nd
  have hi : i ∈ ch b0 := by rw [he]; simp
  have hni : i ∉ pre ++ post := by
    intro c
    have h1 := List.nodup_append.mp nd
    rcases List.mem_append.mp c with c | c
    · exact h1.2.2 i c i (by simp) rfl
    · exact (List.nodup_cons.mp h1.2.1).1 c
  constructor
  · rintro ⟨b, hb⟩
    by_cases hbb : b = b0
    · simp only [upd_apply, hbb, ↓reduceIte] at hb
      refine ⟨fun c => hni (by rw [← c]; exact hb), b0, ?_⟩
      rw [he]
      rcases List.mem_append.mp hb with c | c
      · simp [c]
      · simp [c]
    · simp only [upd_apply, hbb, ↓reduceIte] at hb
      exact ⟨fun c => hbb (t.disjoint hb (by rw [c]; exact hi)), b, hb⟩
  · rintro ⟨hne, b, hb⟩
    by_cases hbb : b = b0
    · refine ⟨b0, ?_⟩
      rw [hbb, he] at hb
      simp only [upd_apply, ↓reduceIte]
      rcases List.mem_append.mp hb with c | c
      · simp [c]
      · rcases List.mem_cons.mp c with c | c
        · exact absurd c hne
        · simp [c]
    · exact ⟨b, by simp [hbb, hb]⟩

/-- `hash_find` on the set: a member with the hash exactly when one
exists. -/
theorem hash_find_member {buckets : Array UInt32} {nodes : Array HashNode} {ch : Nat → List Nat}
    (t : Table buckets nodes ch) (hash : UInt64) {fuel : Nat} (hf : nodes.size < fuel) :
    ∃ r, hash_find buckets nodes hash fuel = some (r, buckets, nodes) ∧
      ((r = NIL ∧ ∀ y, Member ch y → Hs nodes y ≠ hash) ∨
        (Member ch r.toNat ∧ Hs nodes r.toNat = hash)) := by
  obtain ⟨r, e, hr⟩ := hash_find_spec t hash hf
  refine ⟨r, e, ?_⟩
  rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, fun y ⟨b, hb⟩ => h2 b y hb⟩
  · exact Or.inr ⟨⟨_, h1⟩, h2⟩

/-! ## Initialization -/

theorem buckets_loop (n : UInt32) : ∀ (fuel : Nat) (buckets : Array UInt32) (b : UInt32),
    n.toNat = buckets.size → b.toNat ≤ n.toNat → n.toNat - b.toNat < fuel →
    (∀ j, j < b.toNat → Bk buckets j = NILn) →
    ∃ buckets' b', hash_buckets_init.loop1 buckets n b fuel = some (buckets', b') ∧
      buckets'.size = buckets.size ∧ ∀ j, j < buckets.size → Bk buckets' j = NILn := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ h; omega
  | succ fuel ih =>
    intro buckets b hn hle hf hz
    rw [hash_buckets_init.loop1]
    by_cases hlt : b < n
    · rw [if_pos (decide_eq_true hlt)]
      dsimp only
      have hlt' : b.toNat < n.toNat := UInt32.lt_iff_toNat_lt.mp hlt
      have hn32 := n.toNat_lt
      have e1 : (b + (1 : UInt32)).toNat = b.toNat + 1 := Heap.add1 _ (by omega)
      obtain ⟨p', i', e, sz, z⟩ := ih (buckets.setIfInBounds b.toNat NIL) (b + (1 : UInt32))
        (by simpa using hn) (by omega) (by omega)
        (by
          intro j hj
          rw [Bk_set (by omega)]
          by_cases hji : j = b.toNat
          · simp [hji]; rfl
          · simp only [upd_apply, hji, ↓reduceIte]; exact hz j (by omega))
      exact ⟨p', i', e, by simpa using sz, by simpa using z⟩
    · rw [if_neg (fun c => hlt (of_decide_eq_true c))]
      have hlt' : ¬ b.toNat < n.toNat := fun c => hlt (UInt32.lt_iff_toNat_lt.mpr c)
      exact ⟨buckets, b, rfl, rfl, fun j hj => hz j (by omega)⟩

/-- `hash_buckets_init` on a nonempty bucket array gives the empty set,
whatever the hooks hold. -/
theorem hash_buckets_init_spec {buckets : Array UInt32} (nodes : Array HashNode)
    (h0 : 0 < buckets.size) (hb : buckets.size < 4294967296) (hn : nodes.size < 4294967296)
    {fuel : Nat} (hf : buckets.size < fuel) :
    ∃ buckets', hash_buckets_init buckets fuel = some ((), buckets') ∧
      buckets'.size = buckets.size ∧ Table buckets' nodes (fun _ => []) := by
  have hsz : buckets.size.toUInt32.toNat = buckets.size := by
    simp [Nat.toUInt32]; omega
  obtain ⟨b', k', e, sz, z⟩ := buckets_loop buckets.size.toUInt32 fuel buckets (0 : UInt32) hsz
    (Nat.zero_le _) (by rw [hsz]; exact hf) (by intro j hj; exact absurd hj (Nat.not_lt_zero _))
  unfold hash_buckets_init
  simp only [e, bind, Option.bind, pure]
  refine ⟨_, rfl, sz, ⟨by rw [sz]; exact h0, by rw [sz]; exact hb, hn, ?_, ?_, fun _ _ => rfl⟩⟩
  · intro b hbb
    rw [sz] at hbb
    exact z b hbb
  · intro b _ x hx
    cases hx

/-- `hash_node_init` of a hook that is in no chain keeps the set and
leaves the hook unlinked with the hash. -/
theorem hash_node_init_spec {buckets : Array UInt32} {nodes : Array HashNode}
    {ch : Nat → List Nat} (t : Table buckets nodes ch) {i : UInt32} (hi : i.toNat < nodes.size)
    (hout : ∀ b, i.toNat ∉ ch b) (hash : UInt64) (fuel : Nat) :
    ∃ nodes', hash_node_init nodes i hash fuel = some ((), nodes') ∧ Table buckets nodes' ch ∧
      Pv nodes' i.toNat = i.toNat ∧ Hs nodes' i.toNat = hash ∧ nodes'.size = nodes.size ∧
      ∀ j, j ≠ i.toNat → nodes'.getD j default = nodes.getD j default := by
  refine ⟨_, rfl, ?_, ?_, ?_, by simp, ?_⟩
  · have fr : ∀ j, j ≠ i.toNat → (nodes.setIfInBounds i.toNat
        ({ hash := hash, next := NIL, prev := i } : HashNode)).getD j default
          = nodes.getD j default := by
      intro j hj; rw [getD_set _ _ _ _ hi]; simp [hj]
    refine ⟨t.bpos, t.bsz, by simpa using t.nsz, ?_, ?_, t.out⟩
    · intro b hb
      rw [Array.size_setIfInBounds]
      refine Chain.congr ?_ (t.chain b hb)
      intro y hy
      have hyi : y ≠ i.toNat := fun c => hout b (by rw [← c]; exact hy)
      unfold Nx Pv
      rw [fr y hyi]
      exact ⟨rfl, rfl⟩
    · intro b hb x hx
      have hxi : x ≠ i.toNat := fun c => hout b (by rw [← c]; exact hx)
      unfold Hs
      rw [fr x hxi]
      exact t.home b hb x hx
  · unfold Pv; rw [getD_set _ _ _ _ hi]; simp
  · unfold Hs; rw [getD_set _ _ _ _ hi]; simp
  · intro j hj; rw [getD_set _ _ _ _ hi]; simp [hj]

/-! ## The unchecked preconditions

Evaluated by the kernel on the extraction. -/

/-- Hook 0 with hash 5 alone in bucket 1 of two buckets; hook 1 with hash 6
initialized and unlinked. -/
def oneNodes : Array HashNode := #[⟨5, NIL, NIL⟩, ⟨6, NIL, 1⟩]

def oneBuckets : Array UInt32 := #[NIL, 0]

/-- `hash_insert` of a hook that is in the set already links it to itself:
a lookup of another hash of that bucket does not return. -/
theorem insert_member_stuck :
    ((hash_insert oneBuckets oneNodes 0 40).bind
      fun r => (hash_find r.2.1 r.2.2 7 40).map (·.1)) = none := by decide

/-- `hash_erase` of an initialized hook that is in no set changes
nothing. -/
theorem erase_unlinked_noop :
    hash_erase oneBuckets oneNodes 1 40 = some ((), oneBuckets, oneNodes) := by decide

end Oak.Stdlib.Intrusive.HashSet
