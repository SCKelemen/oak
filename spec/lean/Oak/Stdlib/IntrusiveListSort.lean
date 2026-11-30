import Oak.Stdlib.IntrusiveListMerge

/-!
# Oak.Stdlib.IntrusiveListSort — `list_is_sorted` and `list_sort` on the extraction

## What is proved

- `list_is_sorted_spec`: for every hook array whose size fits `u32`, every
  keys array and every list whose `next` walk from the sentinel visits the
  in-range hooks `xs` and returns (the `prev` links are not read), with
  fuel above the length plus one: `list_is_sorted` returns the hook array
  unchanged and answers `true` exactly when the keys are non-decreasing
  along `xs` (`Sorted` of `IntrusiveListMerge.lean`). A key read out of
  range is the default 0 of the extraction (the compiled code traps there
  instead).
- The model of `list_sort`: `msort key xs`, the bottom-up merge sort over
  a stack of pending runs (`feed`, `reduce`, `collapse`) built from
  `merge`. `msort_sorted`: the result is sorted by key; `msort_perm`: it
  is a permutation of the input; `msort_stable`: the elements of every key
  keep their input order (`byKey`); `msort_unique`: any sorted sequence
  that keeps the input order of the elements of every key is `msort`, so
  the model is the stable sort.
- `merge_runs_spec`: `list_merge_runs`, the helper of `list_sort`, on two
  non-empty NIL-terminated runs (`Run`) with no hook in common, in an
  array whose size fits `u32`, with fuel above the sum of the lengths:
  the call returns the head of a run that spells `merge` of the two (the
  first run wins ties), no `prev` link changes and no hook outside the
  two runs changes.
- `phase_spec`, `sort_loop1`: the first loop of `list_sort`. The pending
  runs are stacked through the `prev` links of their heads (`Stk`); the
  number of pending runs is the number of binary digits of the count of
  elements taken (`Depth`), which is what makes the walk over the trailing
  one bits of the count stay inside the stack. One iteration leaves the
  stack `[x] :: reduce count rs`; the loop leaves `feed`.
-/

namespace Oak.Stdlib.Intrusive.ListSort

open Oak.Stdlib.IntrusiveRing
open Oak.Stdlib.Intrusive
open Oak.Stdlib.Intrusive.ListLoops
open Oak.Stdlib.Intrusive.ListMerge

/-! ## `list_is_sorted` -/

theorem sorted_cons_cons (key : Nat → UInt64) (x y : Nat) (r : List Nat) :
    Sorted key (x :: y :: r) ↔ key x ≤ key y ∧ Sorted key (y :: r) := by
  constructor
  · intro h
    have h' := List.pairwise_cons.mp h
    exact ⟨h'.1 y (by simp), h'.2⟩
  · rintro ⟨h1, h2⟩
    refine List.pairwise_cons.mpr ⟨fun z hz => ?_, h2⟩
    rcases List.mem_cons.mp hz with e | e
    · rw [e]
      exact h1
    · exact UInt64.le_trans h1 ((List.pairwise_cons.mp h2).1 z e)

/-- One iteration of the loop of `list_is_sorted`. -/
theorem sorted_eq (links : Array Link) (keys : Array UInt64) (s bound : UInt32) (ok : Bool)
    (i steps : UInt32) (fuel : Nat) :
    list_is_sorted.loop1 links keys s bound ok i steps (fuel + 1) =
      if ok = true ∧ i ≠ s ∧ steps < bound then
        list_is_sorted.loop1 links keys s bound
          (if (links.getD i.toNat default).next ≠ s ∧
              keyOf keys (links.getD i.toNat default).next.toNat < keyOf keys i.toNat
            then false else ok)
          (links.getD i.toNat default).next (steps + 1) fuel
      else some (ok, i, steps) := by
  rw [list_is_sorted.loop1]
  dsimp only
  generalize (links.getD i.toNat default).next = nx
  cases ok
  · simp
  · by_cases h1 : i = s
    · simp [h1]
    · by_cases h2 : steps < bound
      · by_cases h3 : nx = s
        · simp [h1, h2, h3]
        · by_cases h4 : keyOf keys nx.toNat < keyOf keys i.toNat
          · have h4' := h4
            simp [keyOf] at h4'
            simp [h1, h2, h3, h4, h4']
          · have h4' := h4
            simp [keyOf] at h4'
            simp [h1, h2, h3, h4, UInt64.not_lt.mpr h4']
      · simp [h1, h2]

theorem sorted_loop (links : Array Link) (keys : Array UInt64) (s bound : UInt32)
    (hb : bound.toNat = links.size) :
    ∀ (ys : List Nat) (x : Nat) (i steps : UInt32) (fuel : Nat),
    i.toNat = x → Chain (nextOf links) x ys → nextOf links (lastOf x ys) = s.toNat →
    s.toNat ∉ x :: ys → steps.toNat + ys.length + 1 ≤ links.size → ys.length + 1 < fuel →
    ∃ ok i' st', list_is_sorted.loop1 links keys s bound true i steps fuel = some (ok, i', st') ∧
      (ok = true ↔ Sorted (keyOf keys) (x :: ys)) := by
  intro ys
  induction ys with
  | nil =>
    intro x i steps fuel hi _ hclose hs hc hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 2 := ⟨fuel - 2, by simp at hf; omega⟩
    have hne : i ≠ s := fun e => hs (by rw [← hi, e]; simp)
    have hbl := UInt32.toNat_lt bound
    have hlt : steps < bound := UInt32.lt_iff_toNat_lt.mpr (by rw [hb]; simp at hc; omega)
    have hnx : (links.getD i.toNat default).next = s :=
      UInt32.toNat_inj.mp (by rw [hi]; exact hclose)
    refine ⟨true, s, steps + 1, ?_, by simp [Sorted]⟩
    rw [sorted_eq, if_pos ⟨rfl, hne, hlt⟩, hnx, if_neg (fun hc => hc.1 rfl), sorted_eq,
      if_neg (fun hc => hc.2.1 rfl)]
  | cons y ys ih =>
    intro x i steps fuel hi hch hclose hs hc hf
    simp only [List.length_cons] at hc hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 2 := ⟨fuel - 2, by omega⟩
    have hne : i ≠ s := fun e => hs (by rw [← hi, e]; simp)
    have hbl := UInt32.toNat_lt bound
    have hlt : steps < bound := UInt32.lt_iff_toNat_lt.mpr (by rw [hb]; omega)
    have hny : (links.getD i.toNat default).next.toNat = y := by rw [hi]; exact hch.1
    have hnes : (links.getD i.toNat default).next ≠ s := fun e => hs (by rw [← hny, e]; simp)
    have hc1 : (steps + 1).toNat = steps.toNat + 1 := by
      have h1 : (1 : UInt32).toNat = 1 := rfl
      rw [UInt32.toNat_add, h1]
      exact Nat.mod_eq_of_lt (by omega)
    rw [sorted_eq, if_pos ⟨rfl, hne, hlt⟩, sorted_cons_cons]
    by_cases hk : keyOf keys (links.getD i.toNat default).next.toNat < keyOf keys i.toNat
    · rw [if_pos ⟨hnes, hk⟩, sorted_eq, if_neg (fun hc => by simp at hc)]
      refine ⟨false, _, _, rfl, ?_⟩
      rw [hny, hi] at hk
      simp only [Bool.false_eq_true, false_iff]
      exact fun hc => UInt64.not_lt.mpr hc.1 hk
    · rw [if_neg (fun hc => hk hc.2)]
      obtain ⟨ok, i', st', e, hok⟩ := ih y (links.getD i.toNat default).next (steps + 1) (f + 1)
        hny hch.2 (by simpa using hclose) (fun hm => hs (List.mem_cons_of_mem _ hm))
        (by rw [hc1]; omega) (by omega)
      refine ⟨ok, i', st', e, ?_⟩
      rw [hny, hi] at hk
      rw [hok]
      exact ⟨fun h => ⟨UInt64.not_lt.mp hk, h⟩, fun h => h.2⟩

/-- **`list_is_sorted` decides sortedness.** For every hook array whose
size fits `u32`, every keys array and every list whose `next` walk visits
the in-range hooks `xs` and returns, with fuel above the length plus one:
the call returns the hook array unchanged and answers `true` exactly when
the keys are non-decreasing along `xs`. -/
theorem list_is_sorted_spec {links : Array Link} (hsz : links.size < 4294967296)
    (keys : Array UInt64) {s : UInt32} {xs : List Nat} (hs : s.toNat < links.size)
    (hl : ListAt links s.toNat xs) (hlt : ∀ x, x ∈ xs → x < links.size) (fuel : Nat)
    (hf : xs.length + 1 < fuel) :
    ∃ b, list_is_sorted links keys s fuel = some (b, links) ∧
      (b = true ↔ Sorted (keyOf keys) xs) := by
  have hlen := length_le_of_bounded links.size (s.toNat :: xs) (IsList.nodup_cons hl)
    (fun j hj => by
      rcases List.mem_cons.mp hj with e | e
      · exact e ▸ hs
      · exact hlt j e)
  simp only [List.length_cons] at hlen
  have hb : links.size.toUInt32.toNat = links.size := by
    rw [Nat.toUInt32, UInt32.toNat_ofNat']
    exact Nat.mod_eq_of_lt hsz
  have z0 : (0 : UInt32).toNat = 0 := rfl
  cases xs with
  | nil =>
    have hn : (links.getD s.toNat default).next = s := UInt32.toNat_inj.mp (isList_nil.mp hl)
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    refine ⟨true, ?_, by simp [Sorted]⟩
    unfold list_is_sorted
    simp only [hn, sorted_eq, bind, Option.bind, pure]
    simp
  | cons x ys =>
    simp only [List.length_cons] at hlen hf
    obtain ⟨ok, i', st', e, hok⟩ := sorted_loop links keys s links.size.toUInt32 hb ys x
      (links.getD s.toNat default).next 0 fuel hl.chain.1 hl.chain.2 hl.close
      (by
        intro hm
        rcases List.mem_cons.mp hm with e | e
        · exact hl.fresh (by rw [e]; simp)
        · exact hl.fresh (List.mem_cons_of_mem _ e))
      (by rw [z0]; omega) (by omega)
    refine ⟨ok, ?_, hok⟩
    unfold list_is_sorted
    simp only [e, bind, Option.bind, pure]

/-! ## The model of `list_sort` -/

/-- The sequence held by a stack of pending runs, newest run first: the
runs in the order they were made. -/
def flat : List (List Nat) → List Nat
  | [] => []
  | r :: rs => flat rs ++ r

/-- What one iteration does to the pending runs before it pushes: skip one
run per trailing one bit of the count, then, if a bit is left, merge the
run reached with the one below it. -/
def reduce (key : Nat → UInt64) : Nat → List (List Nat) → List (List Nat)
  | _, [] => []
  | bits, r :: rs =>
    if bits % 2 = 1 then r :: reduce key (bits / 2) rs
    else if bits = 0 then r :: rs
    else match rs with
      | [] => [r]
      | older :: rest => merge key older r :: rest

/-- The first loop: every element becomes a run of its own on top of the
reduced stack; `c` counts the elements taken so far. -/
def feed (key : Nat → UInt64) : List Nat → Nat → List (List Nat) → List (List Nat)
  | [], _, rs => rs
  | x :: xs, c, rs => feed key xs (c + 1) ([x] :: reduce key c rs)

/-- The second loop: merge the pending runs, newest first. -/
def collapse (key : Nat → UInt64) : List (List Nat) → List Nat
  | [] => []
  | r :: rs => rs.foldl (fun run older => merge key older run) r

/-- The bottom-up merge sort of `list_sort`. -/
def msort (key : Nat → UInt64) (xs : List Nat) : List Nat := collapse key (feed key xs 0 [])

/-- The elements with key `k`, in order. -/
def byKey (key : Nat → UInt64) (k : UInt64) (l : List Nat) : List Nat :=
  l.filter (fun x => key x == k)

theorem byKey_append (key : Nat → UInt64) (k : UInt64) (a b : List Nat) :
    byKey key k (a ++ b) = byKey key k a ++ byKey key k b := List.filter_append ..

theorem byKey_cons (key : Nat → UInt64) (k : UInt64) (x : Nat) (l : List Nat) :
    byKey key k (x :: l) = if key x = k then x :: byKey key k l else byKey key k l := by
  unfold byKey
  rw [List.filter_cons]
  by_cases h : key x = k <;> simp [h]

/-- A sorted sequence whose first key is above `k` has no element with
key `k`. -/
theorem byKey_nil_of_lt {key : Nat → UInt64} {k : UInt64} {a : Nat} {as : List Nat}
    (hs : Sorted key (a :: as)) (hk : k < key a) : byKey key k (a :: as) = [] := by
  unfold byKey
  refine List.filter_eq_nil_iff.mpr (fun x hx => ?_)
  have hax : key a ≤ key x := by
    rcases List.mem_cons.mp hx with e | e
    · rw [e]
      exact UInt64.le_refl _
    · exact (List.pairwise_cons.mp hs).1 x e
  intro he
  have he' : key x = k := by simpa using he
  rw [he'] at hax
  exact UInt64.not_lt.mpr hax hk

/-- The merge of two sorted sequences keeps the order of equal keys: the
elements of the first sequence, then those of the second. -/
theorem merge_byKey (key : Nat → UInt64) (k : UInt64) :
    ∀ as bs, Sorted key as → Sorted key bs →
      byKey key k (merge key as bs) = byKey key k as ++ byKey key k bs := by
  refine merge_induction key ?_ ?_ ?_ ?_
  · intro bs _ _
    rw [merge_nil_left]
    rfl
  · intro a as _ _
    rw [merge_nil_right]
    exact (List.append_nil _).symm
  · intro a as b bs c ih ha hb
    rw [merge_cons_cons, if_pos c, byKey_cons, ih ha (List.pairwise_cons.mp hb).2,
      byKey_cons (x := b)]
    by_cases hk : key b = k
    · rw [if_pos hk, if_pos hk, byKey_nil_of_lt ha (hk ▸ c)]
      rfl
    · rw [if_neg hk, if_neg hk]
  · intro a as b bs c ih ha hb
    rw [merge_cons_cons, if_neg c, byKey_cons, ih (List.pairwise_cons.mp ha).2 hb,
      byKey_cons (x := a)]
    by_cases hk : key a = k
    · rw [if_pos hk, if_pos hk]
      rfl
    · rw [if_neg hk, if_neg hk]

/-- `Same key a b`: `a` is a rearrangement of `b` that keeps the order of
the elements of every key. -/
def Same (key : Nat → UInt64) (a b : List Nat) : Prop :=
  a.Perm b ∧ ∀ k, byKey key k a = byKey key k b

theorem Same.refl (key : Nat → UInt64) (a : List Nat) : Same key a a :=
  ⟨List.Perm.refl _, fun _ => rfl⟩

theorem Same.trans {key : Nat → UInt64} {a b c : List Nat} (h1 : Same key a b)
    (h2 : Same key b c) : Same key a c :=
  ⟨h1.1.trans h2.1, fun k => (h1.2 k).trans (h2.2 k)⟩

theorem Same.append {key : Nat → UInt64} {a b c d : List Nat} (h1 : Same key a b)
    (h2 : Same key c d) : Same key (a ++ c) (b ++ d) :=
  ⟨h1.1.append h2.1, fun k => by rw [byKey_append, byKey_append, h1.2 k, h2.2 k]⟩

theorem merge_same {key : Nat → UInt64} {as bs : List Nat} (ha : Sorted key as)
    (hb : Sorted key bs) : Same key (merge key as bs) (as ++ bs) :=
  ⟨merge_perm key as bs, fun k => by rw [merge_byKey key k as bs ha hb, byKey_append]⟩

theorem reduce_nil (key : Nat → UInt64) (bits : Nat) : reduce key bits [] = [] := by
  rw [reduce]

theorem reduce_odd (key : Nat → UInt64) {bits : Nat} (h : bits % 2 = 1) (r : List Nat)
    (rs : List (List Nat)) : reduce key bits (r :: rs) = r :: reduce key (bits / 2) rs := by
  cases rs <;> simp [reduce, h]

theorem reduce_zero (key : Nat → UInt64) (rs : List (List Nat)) : reduce key 0 rs = rs := by
  cases rs with
  | nil => exact reduce_nil key 0
  | cons r rs => cases rs <;> simp [reduce]

theorem reduce_merge (key : Nat → UInt64) {bits : Nat} (h : bits % 2 ≠ 1) (h0 : bits ≠ 0)
    (r older : List Nat) (rest : List (List Nat)) :
    reduce key bits (r :: older :: rest) = merge key older r :: rest := by
  simp [reduce, h, h0]

/-- Reducing the stack keeps every run sorted and the sequence the same up
to a rearrangement that keeps the order of equal keys. -/
theorem reduce_spec (key : Nat → UInt64) : ∀ (rs : List (List Nat)) (bits : Nat),
    (∀ r, r ∈ rs → Sorted key r) →
    (∀ r, r ∈ reduce key bits rs → Sorted key r) ∧ Same key (flat (reduce key bits rs)) (flat rs) := by
  intro rs
  induction rs with
  | nil =>
    intro bits h
    rw [reduce_nil]
    exact ⟨h, Same.refl key _⟩
  | cons r rs ih =>
    intro bits h
    by_cases hb : bits % 2 = 1
    · rw [reduce_odd key hb]
      obtain ⟨h1, h2⟩ := ih (bits / 2) (fun q hq => h q (List.mem_cons_of_mem _ hq))
      refine ⟨fun q hq => ?_, Same.append h2 (Same.refl key r)⟩
      rcases List.mem_cons.mp hq with e | e
      · exact e ▸ h r (by simp)
      · exact h1 q e
    · by_cases h0 : bits = 0
      · rw [h0, reduce_zero]
        exact ⟨h, Same.refl key _⟩
      · cases rs with
        | nil =>
          have e : reduce key bits [r] = [r] := by rw [reduce, if_neg hb, if_neg h0]
          rw [e]
          exact ⟨h, Same.refl key _⟩
        | cons older rest =>
          rw [reduce_merge key hb h0]
          have hr := h r (by simp)
          have ho := h older (by simp)
          refine ⟨fun q hq => ?_, ?_⟩
          · rcases List.mem_cons.mp hq with e | e
            · exact e ▸ merge_sorted key older r ho hr
            · exact h q (by simp [e])
          · show Same key (flat rest ++ merge key older r) ((flat rest ++ older) ++ r)
            rw [List.append_assoc]
            exact Same.append (Same.refl key _) (merge_same ho hr)

theorem feed_spec (key : Nat → UInt64) : ∀ (xs : List Nat) (c : Nat) (rs : List (List Nat)),
    (∀ r, r ∈ rs → Sorted key r) →
    (∀ r, r ∈ feed key xs c rs → Sorted key r) ∧ Same key (flat (feed key xs c rs)) (flat rs ++ xs) := by
  intro xs
  induction xs with
  | nil =>
    intro c rs h
    rw [List.append_nil]
    exact ⟨h, Same.refl key _⟩
  | cons x xs ih =>
    intro c rs h
    obtain ⟨h1, h2⟩ := reduce_spec key rs c h
    have hs : ∀ r, r ∈ [x] :: reduce key c rs → Sorted key r := by
      intro r hr
      rcases List.mem_cons.mp hr with e | e
      · rw [e]
        exact List.pairwise_singleton _ _
      · exact h1 r e
    obtain ⟨h3, h4⟩ := ih (c + 1) ([x] :: reduce key c rs) hs
    refine ⟨h3, h4.trans ?_⟩
    show Same key ((flat (reduce key c rs) ++ [x]) ++ xs) (flat rs ++ x :: xs)
    rw [List.append_assoc]
    exact Same.append h2 (Same.refl key _)

theorem collapse_spec (key : Nat → UInt64) : ∀ (rs : List (List Nat)) (r : List Nat),
    (∀ q, q ∈ r :: rs → Sorted key q) →
    Sorted key (collapse key (r :: rs)) ∧ Same key (collapse key (r :: rs)) (flat (r :: rs)) := by
  intro rs
  induction rs with
  | nil =>
    intro r h
    exact ⟨h r (by simp), by
      show Same key r ([] ++ r)
      rw [List.nil_append]
      exact Same.refl key r⟩
  | cons older rest ih =>
    intro r h
    have hr := h r (by simp)
    have ho := h older (by simp)
    obtain ⟨h1, h2⟩ := ih (merge key older r) (fun q hq => by
      rcases List.mem_cons.mp hq with e | e
      · exact e ▸ merge_sorted key older r ho hr
      · exact h q (by simp [e]))
    refine ⟨h1, h2.trans ?_⟩
    show Same key (flat rest ++ merge key older r) ((flat rest ++ older) ++ r)
    rw [List.append_assoc]
    exact Same.append (Same.refl key _) (merge_same ho hr)

theorem msort_spec (key : Nat → UInt64) (xs : List Nat) :
    Sorted key (msort key xs) ∧ Same key (msort key xs) xs := by
  obtain ⟨h1, h2⟩ := feed_spec key xs 0 [] (fun r hr => by cases hr)
  have h2' : Same key (flat (feed key xs 0 [])) xs := by simpa [flat] using h2
  unfold msort
  cases hf : feed key xs 0 [] with
  | nil =>
    rw [hf] at h2'
    exact ⟨List.Pairwise.nil, h2'⟩
  | cons r rs =>
    rw [hf] at h1 h2'
    obtain ⟨h3, h4⟩ := collapse_spec key rs r h1
    exact ⟨h3, h4.trans h2'⟩

/-- The result of `list_sort` is sorted by key. -/
theorem msort_sorted (key : Nat → UInt64) (xs : List Nat) : Sorted key (msort key xs) :=
  (msort_spec key xs).1

/-- The result of `list_sort` is a permutation of the input. -/
theorem msort_perm (key : Nat → UInt64) (xs : List Nat) : (msort key xs).Perm xs :=
  (msort_spec key xs).2.1

/-- The sort is stable: the elements of each key keep their input order. -/
theorem msort_stable (key : Nat → UInt64) (xs : List Nat) (k : UInt64) :
    byKey key k (msort key xs) = byKey key k xs :=
  (msort_spec key xs).2.2 k

theorem mem_msort (key : Nat → UInt64) (xs : List Nat) (x : Nat) : x ∈ msort key xs ↔ x ∈ xs :=
  (msort_perm key xs).mem_iff

/-- A sorted sequence is determined by its elements of each key. -/
theorem sorted_unique (key : Nat → UInt64) : ∀ (a b : List Nat), Sorted key a → Sorted key b →
    (∀ k, byKey key k a = byKey key k b) → a = b := by
  intro a
  induction a with
  | nil =>
    intro b _ _ h
    cases b with
    | nil => rfl
    | cons y b =>
      have := h (key y)
      rw [byKey_cons, if_pos rfl] at this
      cases this
  | cons x a ih =>
    intro b ha hb h
    cases b with
    | nil =>
      have := h (key x)
      rw [byKey_cons, if_pos rfl] at this
      cases this
    | cons y b =>
      have hxy : ¬ key y < key x := by
        intro hlt
        have := h (key y)
        rw [byKey_nil_of_lt ha hlt, byKey_cons, if_pos rfl] at this
        cases this
      have hyx : ¬ key x < key y := by
        intro hlt
        have := h (key x)
        rw [byKey_nil_of_lt hb hlt, byKey_cons, if_pos rfl] at this
        cases this
      have hk : key x = key y := UInt64.le_antisymm (UInt64.not_lt.mp hxy) (UInt64.not_lt.mp hyx)
      have h0 := h (key x)
      rw [byKey_cons, if_pos rfl, byKey_cons, if_pos hk.symm] at h0
      have hxe : x = y := (List.cons.inj h0).1
      subst hxe
      refine congrArg _ (ih b (List.pairwise_cons.mp ha).2 (List.pairwise_cons.mp hb).2 (fun k => ?_))
      have hk' := h k
      rw [byKey_cons, byKey_cons] at hk'
      by_cases c : key x = k
      · rw [if_pos c, if_pos c] at hk'
        exact (List.cons.inj hk').2
      · rw [if_neg c, if_neg c] at hk'
        exact hk'

/-- **The model is the stable sort.** Any sorted sequence that keeps the
input order of the elements of every key is `msort`. -/
theorem msort_unique (key : Nat → UInt64) {xs ys : List Nat} (hs : Sorted key ys)
    (hk : ∀ k, byKey key k ys = byKey key k xs) : ys = msort key xs :=
  sorted_unique key ys (msort key xs) hs (msort_sorted key xs)
    (fun k => (hk k).trans (msort_stable key xs k).symm)

/-! ## NIL-terminated runs -/

/-- `NIL` as an index: no hook of an array that fits `u32`. -/
def nilN : Nat := 4294967295

theorem NIL_toNat : NIL.toNat = nilN := rfl

theorem ne_NIL {i : UInt32} {n : Nat} (h : i.toNat < n) (hn : n < 4294967296) : i ≠ NIL := by
  intro e
  rw [e, NIL_toNat, nilN] at h
  omega

/-- `next[t] = x`. -/
def setNext (cur : Array Link) (t x : UInt32) : Array Link :=
  cur.setIfInBounds t.toNat { (cur.getD t.toNat default) with next := x }

/-- `prev[t] = x`. -/
def setPrev (cur : Array Link) (t x : UInt32) : Array Link :=
  cur.setIfInBounds t.toNat { (cur.getD t.toNat default) with prev := x }

@[simp] theorem setNext_size (cur : Array Link) (t x : UInt32) :
    (setNext cur t x).size = cur.size := by
  simp [setNext]

@[simp] theorem setPrev_size (cur : Array Link) (t x : UInt32) :
    (setPrev cur t x).size = cur.size := by
  simp [setPrev]

theorem nextOf_setNext {cur : Array Link} {t : UInt32} (x : UInt32) (ht : t.toNat < cur.size)
    (j : Nat) : nextOf (setNext cur t x) j = if j = t.toNat then x.toNat else nextOf cur j := by
  simp only [setNext, nextOf_set]
  by_cases c0 : j = t.toNat
  · subst c0
    ring_cases
  · ring_cases

theorem prevOf_setNext (cur : Array Link) (t x : UInt32) (j : Nat) :
    prevOf (setNext cur t x) j = prevOf cur j := by
  simp only [setNext, prevOf_set, getD_prev]
  by_cases c0 : j = t.toNat
  · subst c0
    ring_cases
  · ring_cases

theorem getD_setNext {cur : Array Link} {t x : UInt32} {j : Nat} (h : j ≠ t.toNat) :
    (setNext cur t x).getD j default = cur.getD j default := by
  simp only [setNext, getD_set]
  ring_cases

theorem prevOf_setPrev {cur : Array Link} {t : UInt32} (x : UInt32) (ht : t.toNat < cur.size)
    (j : Nat) : prevOf (setPrev cur t x) j = if j = t.toNat then x.toNat else prevOf cur j := by
  simp only [setPrev, prevOf_set]
  by_cases c0 : j = t.toNat
  · subst c0
    ring_cases
  · ring_cases

theorem nextOf_setPrev (cur : Array Link) (t x : UInt32) (j : Nat) :
    nextOf (setPrev cur t x) j = nextOf cur j := by
  simp only [setPrev, nextOf_set, getD_next]
  by_cases c0 : j = t.toNat
  · subst c0
    ring_cases
  · ring_cases

theorem getD_setPrev {cur : Array Link} {t x : UInt32} {j : Nat} (h : j ≠ t.toNat) :
    (setPrev cur t x).getD j default = cur.getD j default := by
  simp only [setPrev, getD_set]
  ring_cases

/-- `Run N h r`: following `N` from `h` visits exactly `r` and ends at
`NIL`; `h` is the first hook of `r`, or `NIL` when `r` is empty. -/
def Run (N : Nat → Nat) : Nat → List Nat → Prop
  | h, [] => h = nilN
  | h, x :: r => h = x ∧ Run N (N x) r

/-- A run survives any update that leaves the `next` of its hooks alone. -/
theorem run_congr {N N' : Nat → Nat} : ∀ (r : List Nat) (h : Nat),
    (∀ x, x ∈ r → N' x = N x) → Run N h r → Run N' h r := by
  intro r
  induction r with
  | nil => intro h _ hr; exact hr
  | cons x r ih =>
    intro h hN hr
    refine ⟨hr.1, ?_⟩
    rw [hN x (by simp)]
    exact ih _ (fun y hy => hN y (List.mem_cons_of_mem _ hy)) hr.2

theorem run_mem {N : Nat → Nat} {h : Nat} {r : List Nat} (hr : Run N h r) (hne : r ≠ []) :
    h ∈ r := by
  cases r with
  | nil => exact absurd rfl hne
  | cons x r =>
    rw [hr.1]
    simp

/-- A chain followed by a run is a run. -/
theorem chain_run {N : Nat → Nat} : ∀ (xs : List Nat) (a : Nat) (ys : List Nat), Chain N a xs →
    Run N (N (lastOf a xs)) ys → Run N (N a) (xs ++ ys) := by
  intro xs
  induction xs with
  | nil => intro a ys _ hr; exact hr
  | cons x xs ih =>
    intro a ys hch hr
    exact ⟨hch.1, ih x ys hch.2 hr⟩

/-- Storing the head of a run into the `next` of the last hook of a chain
makes one run of the two. -/
theorem runs_finish {cur : Array Link} {hd : Nat} {dn rest : List Nat} {tail c : UInt32}
    (hnd : (hd :: dn ++ rest).Nodup) (hlt : tail.toNat < cur.size)
    (hch : Chain (nextOf cur) hd dn) (ht : tail.toNat = lastOf hd dn)
    (hr : Run (nextOf cur) c.toNat rest) :
    Run (nextOf (setNext cur tail c)) hd (hd :: dn ++ rest) := by
  have htm : tail.toNat ∈ hd :: dn := ht ▸ lastOf_mem_cons hd dn
  have hN := nextOf_setNext (cur := cur) c hlt
  have h1 : Chain (nextOf (setNext cur tail c)) hd dn := by
    refine chain_congr (by hooks_tac) (fun x _ hne => ?_) hch
    rw [hN, if_neg (by rw [ht]; exact hne)]
  have h2 : Run (nextOf (setNext cur tail c)) (nextOf (setNext cur tail c) (lastOf hd dn)) rest := by
    rw [hN, if_pos ht.symm]
    refine run_congr rest _ (fun x hx => ?_) hr
    have hxt : x ≠ tail.toNat := by
      intro e
      subst e
      hooks_tac
    rw [hN, if_neg hxt]
  exact ⟨rfl, chain_run dn hd rest h1 h2⟩

/-! ## `list_merge_runs` -/

/-- One iteration of the loop of `list_merge_runs`. -/
theorem runs_eq (cur : Array Link) (keys : Array UInt64) (a b tail : UInt32) (fuel : Nat) :
    list_merge_runs.loop1 cur keys a b tail (fuel + 1) =
      if a ≠ NIL ∧ b ≠ NIL then
        if keyOf keys b.toNat < keyOf keys a.toNat then
          list_merge_runs.loop1 (setNext cur tail b) keys a
            ((setNext cur tail b).getD b.toNat default).next b fuel
        else
          list_merge_runs.loop1 (setNext cur tail a) keys
            ((setNext cur tail a).getD a.toNat default).next b a fuel
      else some (cur, a, b, tail) := by
  rw [list_merge_runs.loop1]
  by_cases h1 : a = NIL
  · simp [h1]
  · by_cases h2 : b = NIL
    · simp [h2]
    · have hc : (a != NIL && b != NIL) = true := by simp [h1, h2]
      have hc' : a ≠ NIL ∧ b ≠ NIL := ⟨h1, h2⟩
      rw [if_pos hc, if_pos hc']
      by_cases h3 : keyOf keys b.toNat < keyOf keys a.toNat
      · have h3' : decide (keys.getD b.toNat 0 < keys.getD a.toNat 0) = true := decide_eq_true h3
        rw [if_pos h3', if_pos h3]
        rfl
      · have h3' : ¬(decide (keys.getD b.toNat 0 < keys.getD a.toNat 0) = true) :=
          fun hd => h3 (of_decide_eq_true hd)
        rw [if_neg h3', if_neg h3]
        rfl

/-- The store of `list_merge_runs` after its loop. -/
def runsFin (out : Array Link) (a b tail : UInt32) : Array Link :=
  setNext out tail (if a != NIL then a else b)

theorem split_facts {hd : Nat} {dn as bs : List Nat} (h : (hd :: dn ++ as ++ bs).Nodup) :
    (hd :: dn).Nodup ∧ (∀ z, z ∈ as → z ∉ hd :: dn) ∧ (∀ z, z ∈ bs → z ∉ hd :: dn) ∧
      (hd :: dn ++ as).Nodup ∧ (hd :: dn ++ bs).Nodup := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> hooks_tac

theorem take_b_facts {hd x y : Nat} {dn as bs : List Nat}
    (h : (hd :: dn ++ (x :: as) ++ (y :: bs)).Nodup) :
    (hd :: (dn ++ [y]) ++ (x :: as) ++ bs).Nodup ∧
      ∀ z, z ∈ hd :: (dn ++ [y]) ++ (x :: as) ++ bs → z ∈ hd :: dn ++ (x :: as) ++ (y :: bs) := by
  refine ⟨?_, ?_⟩ <;> hooks_tac

theorem take_a_facts {hd x y : Nat} {dn as bs : List Nat}
    (h : (hd :: dn ++ (x :: as) ++ (y :: bs)).Nodup) :
    (hd :: (dn ++ [x]) ++ as ++ (y :: bs)).Nodup ∧
      ∀ z, z ∈ hd :: (dn ++ [x]) ++ as ++ (y :: bs) → z ∈ hd :: dn ++ (x :: as) ++ (y :: bs) := by
  refine ⟨?_, ?_⟩ <;> hooks_tac

/-- Linking the hook `x` after the last hook of a chain. -/
theorem runs_step {cur : Array Link} {hd x : Nat} {dn : List Nat} {tail c : UInt32}
    (hnd : (hd :: dn).Nodup) (htl : tail.toNat < cur.size)
    (hch : Chain (nextOf cur) hd dn) (ht : tail.toNat = lastOf hd dn) (hc : c.toNat = x) :
    Chain (nextOf (setNext cur tail c)) hd (dn ++ [x]) ∧ c.toNat = lastOf hd (dn ++ [x]) ∧
      ∀ (r : List Nat) (h : Nat), tail.toNat ∉ r → Run (nextOf cur) h r →
        Run (nextOf (setNext cur tail c)) h r := by
  have hN := nextOf_setNext (cur := cur) c htl
  refine ⟨(chain_append _ hd dn [x]).mpr ⟨chain_congr hnd (fun z _ hne => ?_) hch, ?_, trivial⟩,
    by rw [lastOf_snoc, hc], fun r h hr hrun => run_congr r h (fun z hz => ?_) hrun⟩
  · rw [hN, if_neg (by rw [ht]; exact hne)]
  · rw [hN, if_pos ht.symm, hc]
  · rw [hN, if_neg (fun e => hr (by rw [← e]; exact hz))]

/-- The state of the loop of `list_merge_runs` at its exit. -/
theorem runs_exit {cur : Array Link} {H : List Nat} {hd : Nat} {dn rest : List Nat}
    {tail c : UInt32} (hnd : (hd :: dn ++ rest).Nodup) (hsub : ∀ x, x ∈ hd :: dn → x ∈ H)
    (hlt : ∀ x, x ∈ H → x < cur.size)
    (hch : Chain (nextOf cur) hd dn) (ht : tail.toNat = lastOf hd dn)
    (hr : Run (nextOf cur) c.toNat rest) :
    (setNext cur tail c).size = cur.size ∧
      Run (nextOf (setNext cur tail c)) hd (hd :: dn ++ rest) ∧
      (∀ j, prevOf (setNext cur tail c) j = prevOf cur j) ∧
      ∀ j, j ∉ H → (setNext cur tail c).getD j default = cur.getD j default := by
  have htm : tail.toNat ∈ hd :: dn := ht ▸ lastOf_mem_cons hd dn
  exact ⟨setNext_size _ _ _, runs_finish hnd (hlt _ (hsub _ htm)) hch ht hr,
    fun j => prevOf_setNext _ _ _ _, fun j hj => getD_setNext (fun e => hj (hsub _ (e ▸ htm)))⟩

/-- The loop of `list_merge_runs` and the store after it: the hooks linked
so far, then the merge of what is left of the two runs, are one run. -/
theorem runs_loop (keys : Array UInt64) (H : List Nat) (hd : Nat) :
    ∀ (n : Nat) (dn as bs : List Nat) (cur : Array Link) (a b tail : UInt32) (fuel : Nat),
    as.length + bs.length ≤ n → n < fuel → cur.size < 4294967296 →
    (hd :: dn ++ as ++ bs).Nodup → (∀ x, x ∈ hd :: dn ++ as ++ bs → x ∈ H) →
    (∀ x, x ∈ H → x < cur.size) →
    Chain (nextOf cur) hd dn → tail.toNat = lastOf hd dn →
    Run (nextOf cur) a.toNat as → Run (nextOf cur) b.toNat bs →
    ∃ out a' b' tail', list_merge_runs.loop1 cur keys a b tail fuel = some (out, a', b', tail') ∧
      (runsFin out a' b' tail').size = cur.size ∧
      Run (nextOf (runsFin out a' b' tail')) hd (hd :: dn ++ merge (keyOf keys) as bs) ∧
      (∀ j, prevOf (runsFin out a' b' tail') j = prevOf cur j) ∧
      ∀ j, j ∉ H → (runsFin out a' b' tail').getD j default = cur.getD j default := by
  intro n
  induction n with
  | zero =>
    intro dn as bs cur a b tail fuel hn hf hsz hnd hsub hlt hch ht hra hrb
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have has : as = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst has
    have ha : a = NIL := UInt32.toNat_inj.mp hra
    rw [runs_eq, if_neg (fun hc => hc.1 ha)]
    have hfin : runsFin cur a b tail = setNext cur tail b := by simp [runsFin, ha]
    refine ⟨cur, a, b, tail, rfl, ?_⟩
    rw [hfin, merge_nil_left]
    exact runs_exit (by simpa using hnd) (fun x hx => hsub x (List.mem_append_left _ (List.mem_append_left _ hx))) hlt hch ht hrb
  | succ n ih =>
    intro dn as bs cur a b tail fuel hn hf hsz hnd hsub hlt hch ht hra hrb
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    obtain ⟨hnd0, hda, hdb, hnda, hndb⟩ := split_facts hnd
    have hsub0 : ∀ x, x ∈ hd :: dn → x ∈ H := fun x hx => hsub x (List.mem_append_left _ (List.mem_append_left _ hx))
    have htm : tail.toNat ∈ hd :: dn := ht ▸ lastOf_mem_cons hd dn
    have htl : tail.toNat < cur.size := hlt _ (hsub0 _ htm)
    cases as with
    | nil =>
      have ha : a = NIL := UInt32.toNat_inj.mp hra
      rw [runs_eq, if_neg (fun hc => hc.1 ha)]
      have hfin : runsFin cur a b tail = setNext cur tail b := by simp [runsFin, ha]
      refine ⟨cur, a, b, tail, rfl, ?_⟩
      rw [hfin, merge_nil_left]
      exact runs_exit hndb hsub0 hlt hch ht hrb
    | cons x as =>
      have hax : a.toNat = x := hra.1
      have hxl : x < cur.size := hlt _ (hsub _ (by simp))
      have ha : a ≠ NIL := ne_NIL (hax ▸ hxl) hsz
      cases bs with
      | nil =>
        have hb : b = NIL := UInt32.toNat_inj.mp hrb
        rw [runs_eq, if_neg (fun hc => hc.2 hb)]
        have hfin : runsFin cur a b tail = setNext cur tail a := by simp [runsFin, ha]
        refine ⟨cur, a, b, tail, rfl, ?_⟩
        rw [hfin, merge_nil_right]
        exact runs_exit hnda hsub0 hlt hch ht hra
      | cons y bs =>
        simp only [List.length_cons] at hn
        have hby : b.toNat = y := hrb.1
        have hyl : y < cur.size := hlt _ (hsub _ (by simp))
        have hb : b ≠ NIL := ne_NIL (hby ▸ hyl) hsz
        have hkey : keyOf keys b.toNat < keyOf keys a.toNat ↔ keyOf keys y < keyOf keys x := by
          rw [hax, hby]
        have hta : tail.toNat ∉ x :: as := fun hm => hda _ hm htm
        have htb : tail.toNat ∉ y :: bs := fun hm => hdb _ hm htm
        have hta' : tail.toNat ∉ as := fun hm => hta (List.mem_cons_of_mem _ hm)
        have htb' : tail.toNat ∉ bs := fun hm => htb (List.mem_cons_of_mem _ hm)
        have hxt : x ≠ tail.toNat := fun e => hta (by simp [e])
        have hyt : y ≠ tail.toNat := fun e => htb (by simp [e])
        rw [runs_eq, if_pos ⟨ha, hb⟩, merge_cons_cons]
        by_cases c : keyOf keys b.toNat < keyOf keys a.toNat
        · rw [if_pos c, if_pos (hkey.mp c)]
          obtain ⟨s1, s2, s3⟩ := runs_step (c := b) hnd0 htl hch ht hby
          obtain ⟨f1, f2⟩ := take_b_facts hnd
          have hnb : ((setNext cur tail b).getD b.toNat default).next.toNat = nextOf cur y := by
            rw [getD_next, hby, nextOf_setNext b htl, if_neg hyt]
          obtain ⟨out, a', b', tail', e, h1, h2, h3, h4⟩ :=
            ih (dn ++ [y]) (x :: as) bs (setNext cur tail b) a
              ((setNext cur tail b).getD b.toNat default).next b f
              (by simp only [List.length_cons]; omega) (by omega) (by simpa using hsz)
              f1 (fun z hz => hsub z (f2 z hz))
              (fun z hz => by simpa using hlt z hz) s1 s2 (s3 _ _ hta hra)
              (by rw [hnb]; exact s3 _ _ htb' hrb.2)
          refine ⟨out, a', b', tail', e, by simpa using h1, ?_, fun j => by
            rw [h3, prevOf_setNext], fun j hj => by
            rw [h4 j hj]
            exact getD_setNext (fun e => hj (hsub0 _ (e ▸ htm)))⟩
          simpa [List.append_assoc] using h2
        · rw [if_neg c, if_neg (fun hc => c (hkey.mpr hc))]
          obtain ⟨s1, s2, s3⟩ := runs_step (c := a) hnd0 htl hch ht hax
          obtain ⟨f1, f2⟩ := take_a_facts hnd
          have hna : ((setNext cur tail a).getD a.toNat default).next.toNat = nextOf cur x := by
            rw [getD_next, hax, nextOf_setNext a htl, if_neg hxt]
          obtain ⟨out, a', b', tail', e, h1, h2, h3, h4⟩ :=
            ih (dn ++ [x]) as (y :: bs) (setNext cur tail a)
              ((setNext cur tail a).getD a.toNat default).next b a f
              (by simp only [List.length_cons]; omega) (by omega) (by simpa using hsz)
              f1 (fun z hz => hsub z (f2 z hz))
              (fun z hz => by simpa using hlt z hz) s1 s2
              (by rw [hna]; exact s3 _ _ hta' hra.2) (s3 _ _ htb hrb)
          refine ⟨out, a', b', tail', e, by simpa using h1, ?_, fun j => by
            rw [h3, prevOf_setNext], fun j hj => by
            rw [h4 j hj]
            exact getD_setNext (fun e => hj (hsub0 _ (e ▸ htm)))⟩
          simpa [List.append_assoc] using h2

theorem list_merge_runs_eq (links : Array Link) (keys : Array UInt64) (first second : UInt32)
    (fuel : Nat) :
    list_merge_runs links keys first second fuel =
      if keyOf keys second.toNat < keyOf keys first.toNat then
        (list_merge_runs.loop1 links keys first (links.getD second.toNat default).next second
          fuel).bind (fun r => some (second, runsFin r.1 r.2.1 r.2.2.1 r.2.2.2))
      else
        (list_merge_runs.loop1 links keys (links.getD first.toNat default).next second first
          fuel).bind (fun r => some (first, runsFin r.1 r.2.1 r.2.2.1 r.2.2.2)) := by
  unfold list_merge_runs
  dsimp only
  by_cases h3 : keyOf keys second.toNat < keyOf keys first.toNat
  · have h3' : decide (keys.getD second.toNat 0 < keys.getD first.toNat 0) = true :=
      decide_eq_true h3
    rw [if_pos h3', if_pos h3]
    simp only [bind, Option.bind, pure]
    generalize list_merge_runs.loop1 links keys first (links.getD second.toNat default).next
      second fuel = res
    cases res with
    | none => rfl
    | some r => rfl
  · have h3' : ¬(decide (keys.getD second.toNat 0 < keys.getD first.toNat 0) = true) :=
      fun hd => h3 (of_decide_eq_true hd)
    rw [if_neg h3', if_neg h3]
    simp only [bind, Option.bind, pure]
    generalize list_merge_runs.loop1 links keys (links.getD first.toNat default).next
      second first fuel = res
    cases res with
    | none => rfl
    | some r => rfl

theorem merge_ne_nil (key : Nat → UInt64) {as : List Nat} (bs : List Nat) (h : as ≠ []) :
    merge key as bs ≠ [] := by
  cases as with
  | nil => exact absurd rfl h
  | cons a as =>
    intro e
    have := (mem_merge key a (a :: as) bs).mpr (Or.inl (by simp))
    rw [e] at this
    cases this

/-- **`list_merge_runs` is the stable merge of two runs.** For two
non-empty NIL-terminated runs with no hook in common, with fuel above the
sum of the lengths: the call returns the head of a run that spells
`merge` of the two, no `prev` link changes and no hook outside the two
runs changes. -/
theorem merge_runs_spec {cur : Array Link} (keys : Array UInt64) {first second : UInt32}
    {as bs : List Nat} (hsz : cur.size < 4294967296) (ha : as ≠ []) (hb : bs ≠ [])
    (hra : Run (nextOf cur) first.toNat as) (hrb : Run (nextOf cur) second.toNat bs)
    (hnd : (as ++ bs).Nodup) (hlt : ∀ x, x ∈ as ++ bs → x < cur.size) (fuel : Nat)
    (hf : as.length + bs.length < fuel) :
    ∃ out head, list_merge_runs cur keys first second fuel = some (head, out) ∧
      out.size = cur.size ∧ Run (nextOf out) head.toNat (merge (keyOf keys) as bs) ∧
      (∀ j, prevOf out j = prevOf cur j) ∧
      ∀ j, j ∉ as ++ bs → out.getD j default = cur.getD j default := by
  obtain ⟨x, as, rfl⟩ : ∃ x t, as = x :: t := by
    cases as with
    | nil => exact absurd rfl ha
    | cons x t => exact ⟨x, t, rfl⟩
  obtain ⟨y, bs, rfl⟩ : ∃ y t, bs = y :: t := by
    cases bs with
    | nil => exact absurd rfl hb
    | cons y t => exact ⟨y, t, rfl⟩
  have hax : first.toNat = x := hra.1
  have hby : second.toNat = y := hrb.1
  simp only [List.length_cons] at hf
  have hkey : keyOf keys second.toNat < keyOf keys first.toNat ↔ keyOf keys y < keyOf keys x := by
    rw [hax, hby]
  rw [list_merge_runs_eq, merge_cons_cons]
  by_cases c : keyOf keys second.toNat < keyOf keys first.toNat
  · rw [if_pos c, if_pos (hkey.mp c)]
    obtain ⟨out, a', b', tail', e, h1, h2, h3, h4⟩ :=
      runs_loop keys (x :: as ++ y :: bs) y (as.length + 1 + bs.length) [] (x :: as) bs cur first
        (cur.getD second.toNat default).next second fuel (by simp only [List.length_cons]; omega)
        (by omega) hsz (by hooks_tac) (fun z hz => by hooks_tac) hlt trivial hby hra
        (by rw [getD_next, hby]; exact hrb.2)
    refine ⟨runsFin out a' b' tail', second, by rw [e]; rfl, h1, ?_, h3, h4⟩
    rw [hby]
    exact h2
  · rw [if_neg c, if_neg (fun hc => c (hkey.mpr hc))]
    obtain ⟨out, a', b', tail', e, h1, h2, h3, h4⟩ :=
      runs_loop keys (x :: as ++ y :: bs) x (as.length + (bs.length + 1)) [] as (y :: bs) cur
        (cur.getD first.toNat default).next second first fuel
        (by simp only [List.length_cons]; omega)
        (by omega) hsz (by hooks_tac) (fun z hz => by hooks_tac) hlt trivial hax
        (by rw [getD_next, hax]; exact hra.2) hrb
    refine ⟨runsFin out a' b' tail', first, by rw [e]; rfl, h1, ?_, h3, h4⟩
    rw [hax]
    exact h2

/-! ## The pending stack -/

/-- `Stk N P p rs`: the pending runs `rs`, newest first, each a non-empty
run through `N`, are stacked through `P`: `p` is the head of the newest
run, `P` of the head of a run is the head of the run below it, and `NIL`
below the oldest. -/
def Stk (N P : Nat → Nat) : Nat → List (List Nat) → Prop
  | p, [] => p = nilN
  | p, r :: rs => r ≠ [] ∧ Run N p r ∧ Stk N P (P p) rs

/-- A stack survives any update that leaves the links of its hooks alone. -/
theorem stk_congr {N P N' P' : Nat → Nat} : ∀ (rs : List (List Nat)) (p : Nat),
    (∀ x, x ∈ flat rs → N' x = N x ∧ P' x = P x) → Stk N P p rs → Stk N' P' p rs := by
  intro rs
  induction rs with
  | nil => intro p _ h; exact h
  | cons r rs ih =>
    intro p h hs
    obtain ⟨hne, hr, hs'⟩ := hs
    have hp : p ∈ r := run_mem hr hne
    refine ⟨hne, run_congr r p (fun x hx => (h x (List.mem_append_right _ hx)).1) hr, ?_⟩
    rw [(h p (List.mem_append_right _ hp)).2]
    exact ih _ (fun x hx => h x (List.mem_append_left _ hx)) hs'

theorem reduce_perm (key : Nat → UInt64) : ∀ (rs : List (List Nat)) (bits : Nat),
    (flat (reduce key bits rs)).Perm (flat rs) := by
  intro rs
  induction rs with
  | nil =>
    intro bits
    rw [reduce_nil]
  | cons r rs ih =>
    intro bits
    by_cases hb : bits % 2 = 1
    · rw [reduce_odd key hb]
      exact (ih (bits / 2)).append (List.Perm.refl r)
    · by_cases h0 : bits = 0
      · rw [h0, reduce_zero]
      · cases rs with
        | nil =>
          have e : reduce key bits [r] = [r] := by simp [reduce, hb, h0]
          rw [e]
        | cons older rest =>
          rw [reduce_merge key hb h0]
          show (flat rest ++ merge key older r).Perm ((flat rest ++ older) ++ r)
          rw [List.append_assoc]
          exact (List.Perm.refl _).append (merge_perm key older r)

theorem feed_perm (key : Nat → UInt64) : ∀ (xs : List Nat) (c : Nat) (rs : List (List Nat)),
    (flat (feed key xs c rs)).Perm (flat rs ++ xs) := by
  intro xs
  induction xs with
  | nil =>
    intro c rs
    rw [List.append_nil]
    exact List.Perm.refl _
  | cons x xs ih =>
    intro c rs
    refine (ih (c + 1) ([x] :: reduce key c rs)).trans ?_
    show ((flat (reduce key c rs) ++ [x]) ++ xs).Perm (flat rs ++ x :: xs)
    rw [List.append_assoc]
    exact (reduce_perm key rs c).append (List.Perm.refl _)

/-- `Depth c k`: a count `c` of elements taken has `k` binary digits, the
number of pending runs. -/
def Depth (c k : Nat) : Prop := c < 2 ^ k ∧ (k = 0 ∨ 2 ^ (k - 1) ≤ c)

theorem depth_le {c k : Nat} (h : Depth c k) : k ≤ c := by
  rcases h.2 with e | e
  · omega
  · have := Nat.lt_two_pow_self (n := k - 1)
    omega

/-- Reducing merges two runs unless the count plus one is a power of two. -/
theorem reduce_length (key : Nat → UInt64) : ∀ (rs : List (List Nat)) (bits : Nat),
    Depth bits rs.length →
    (reduce key bits rs).length + (if bits + 1 = 2 ^ rs.length then 0 else 1) = rs.length := by
  intro rs
  induction rs with
  | nil =>
    intro bits h
    have h1 : bits < 2 ^ 0 := h.1
    have h0 : bits = 0 := by omega
    subst h0
    simp [reduce_nil]
  | cons r rs ih =>
    intro bits h
    obtain ⟨h1, h2⟩ := h
    simp only [List.length_cons] at h1 h2 ⊢
    have hp : 2 ^ (rs.length + 1) = 2 * 2 ^ rs.length := by rw [Nat.pow_succ, Nat.mul_comm]
    have h2' : 2 ^ rs.length ≤ bits := by
      rcases h2 with e | e
      · omega
      · simpa using e
    have hpos : 0 < 2 ^ rs.length := Nat.two_pow_pos _
    rw [hp] at h1
    by_cases hb : bits % 2 = 1
    · rw [reduce_odd key hb, List.length_cons]
      have hd : Depth (bits / 2) rs.length := by
        refine ⟨by omega, ?_⟩
        cases hl : rs.length with
        | zero => exact Or.inl rfl
        | succ m =>
          right
          rw [hl, Nat.pow_succ] at h2'
          simp only [Nat.add_sub_cancel]
          omega
      have := ih (bits / 2) hd
      split at this <;> split <;> omega
    · cases rs with
      | nil =>
        simp only [List.length_nil, Nat.pow_zero] at h1 h2'
        omega
      | cons older rest =>
        simp only [List.length_cons] at hp h1 h2' ⊢
        rw [reduce_merge key hb (by omega), if_neg (by omega)]
        simp only [List.length_cons]

/-- Pushing a run of one element after reducing keeps the number of
pending runs equal to the number of binary digits of the count. -/
theorem depth_push (key : Nat → UInt64) {rs : List (List Nat)}
    (h : Depth (flat rs).length rs.length) (x : Nat) :
    Depth (flat ([x] :: reduce key (flat rs).length rs)).length
      ([x] :: reduce key (flat rs).length rs).length := by
  have hl := reduce_length key rs _ h
  have hpl : (flat ([x] :: reduce key (flat rs).length rs)).length = (flat rs).length + 1 := by
    show (flat (reduce key (flat rs).length rs) ++ [x]).length = _
    rw [List.length_append, (reduce_perm key rs _).length_eq]
    rfl
  rw [hpl, List.length_cons]
  obtain ⟨h1, h2⟩ := h
  generalize (flat rs).length = c at *
  generalize (reduce key c rs).length = L at *
  generalize rs.length = k at *
  have hp : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [Nat.pow_succ, Nat.mul_comm]
  have hpos : 0 < 2 ^ L := Nat.two_pow_pos _
  refine ⟨?_, Or.inr ?_⟩
  · split at hl
    · have : L = k := by omega
      subst this
      omega
    · have : k = L + 1 := by omega
      subst this
      omega
  · simp only [Nat.add_sub_cancel]
    split at hl
    · have : L = k := by omega
      subst this
      omega
    · have : k = L + 1 := by omega
      subst this
      rcases h2 with e | e
      · omega
      · simp only [Nat.add_sub_cancel] at e
        omega

theorem odd_iff (b : UInt32) :
    ((b &&& (1 : UInt32)) != (0 : UInt32)) = true ↔ b.toNat % 2 = 1 := by
  have h1 : (b &&& (1 : UInt32)).toNat = b.toNat % 2 := by
    rw [UInt32.toNat_and]
    exact Nat.and_one_is_mod _
  constructor
  · intro h
    have hne : (b &&& (1 : UInt32)) ≠ 0 := by simpa using h
    have : (b &&& (1 : UInt32)).toNat ≠ 0 := fun e => hne (UInt32.toNat_inj.mp e)
    omega
  · intro h
    have hne : (b &&& (1 : UInt32)) ≠ 0 := by
      intro e
      rw [e] at h1
      have z0 : (0 : UInt32).toNat = 0 := rfl
      omega
    simpa using hne

theorem shift_toNat (b : UInt32) : (b >>> (1 : UInt32)).toNat = b.toNat / 2 := by
  rw [UInt32.toNat_shiftRight]
  rfl

/-- One iteration of the inner loop of `list_sort`. -/
theorem loop2_eq (cur : Array Link) (slot at_ bits : UInt32) (fuel : Nat) :
    list_sort.loop2 cur slot at_ bits (fuel + 1) =
      if bits.toNat % 2 = 1 then
        list_sort.loop2 cur at_ (cur.getD at_.toNat default).prev (bits >>> (1 : UInt32)) fuel
      else some (slot, at_, bits) := by
  rw [list_sort.loop2]
  by_cases h : bits.toNat % 2 = 1
  · rw [if_pos ((odd_iff bits).mpr h), if_pos h]
  · rw [if_neg (fun hc => h ((odd_iff bits).mp hc)), if_neg h]
    rfl

/-- The merge of one iteration of `list_sort`, after its inner loop
stopped at `at_` with the link to it held by `slot`. -/
def sortBranch (cur : Array Link) (keys : Array UInt64) (pending slot at_ bits : UInt32)
    (fuel : Nat) : Option (Array Link × UInt32) :=
  if bits ≠ 0 then
    (list_merge_runs cur keys (cur.getD at_.toNat default).prev at_ fuel).bind fun r =>
      if slot = NIL then
        some (setPrev r.2 r.1
          (cur.getD (cur.getD at_.toNat default).prev.toNat default).prev, r.1)
      else
        some (setPrev (setPrev r.2 r.1
          (cur.getD (cur.getD at_.toNat default).prev.toNat default).prev) slot r.1, pending)
  else some (cur, pending)

/-- The inner loop of `list_sort` followed by the merge. -/
def sortPhase (cur : Array Link) (keys : Array UInt64) (pending slot at_ bits : UInt32)
    (f2 fm : Nat) : Option (Array Link × UInt32) :=
  (list_sort.loop2 cur slot at_ bits f2).bind fun r =>
    sortBranch cur keys pending r.1 r.2.1 r.2.2 fm

theorem phase_even (cur : Array Link) (keys : Array UInt64) (pending slot at_ : UInt32)
    {bits : UInt32} (h : bits.toNat % 2 ≠ 1) (f fm : Nat) :
    sortPhase cur keys pending slot at_ bits (f + 1) fm =
      sortBranch cur keys pending slot at_ bits fm := by
  unfold sortPhase
  rw [loop2_eq, if_neg h]
  rfl

theorem phase_odd (cur : Array Link) (keys : Array UInt64) (pending slot at_ : UInt32)
    {bits : UInt32} (h : bits.toNat % 2 = 1) (f fm : Nat) :
    sortPhase cur keys pending slot at_ bits (f + 1) fm =
      sortPhase cur keys pending at_ (cur.getD at_.toNat default).prev (bits >>> (1 : UInt32))
        f fm := by
  unfold sortPhase
  rw [loop2_eq, if_pos h]

theorem branch_zero (cur : Array Link) (keys : Array UInt64) (pending slot at_ : UInt32)
    {bits : UInt32} (h : bits.toNat = 0) (fm : Nat) :
    sortBranch cur keys pending slot at_ bits fm = some (cur, pending) := by
  have h0 : bits = 0 := UInt32.toNat_inj.mp h
  unfold sortBranch
  rw [if_neg (fun hc => hc h0)]

theorem nextOf_of_getD {a b : Array Link} {j : Nat}
    (h : a.getD j default = b.getD j default) : nextOf a j = nextOf b j := by
  unfold nextOf
  rw [h]

theorem prevOf_of_getD {a b : Array Link} {j : Nat}
    (h : a.getD j default = b.getD j default) : prevOf a j = prevOf b j := by
  unfold prevOf
  rw [h]

theorem stack_facts {r older : List Nat} {rest : List (List Nat)}
    (h : (flat (r :: older :: rest)).Nodup) :
    (older ++ r).Nodup ∧ (∀ x, x ∈ flat rest → x ∉ older ++ r) ∧
      (∀ x, x ∈ older ++ r → x ∈ flat (r :: older :: rest)) ∧
      (∀ x, x ∈ flat rest → x ∈ flat (r :: older :: rest)) ∧
      older.length + r.length ≤ (flat (r :: older :: rest)).length := by
  simp only [flat] at h ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · hooks_tac
  · hooks_tac
  · hooks_tac
  · hooks_tac
  · simp only [List.length_append]
    omega

/-- What the link to the run reached says before and after a phase that
leaves it alone. -/
theorem slot_facts {cur : Array Link} {pending slot at_ : UInt32} {F : List Nat}
    (hsz : cur.size < 4294967296)
    (h : (slot = NIL ∧ at_ = pending) ∨
      (slot.toNat < cur.size ∧ slot.toNat ∉ F ∧ prevOf cur slot.toNat = at_.toNat)) :
    (slot = NIL → pending.toNat = at_.toNat) ∧
      (slot ≠ NIL → slot.toNat < cur.size ∧ slot.toNat ∉ F ∧
        prevOf cur slot.toNat = at_.toNat) := by
  rcases h with ⟨h1, h2⟩ | h
  · exact ⟨fun _ => by rw [h2], fun hc => absurd h1 hc⟩
  · exact ⟨fun hc => absurd hc (ne_NIL h.1 hsz), fun _ => h⟩

/-- **One iteration of `list_sort` before the push: the pending-stack
invariant.** From a link `slot` to the run at `at_` (the variable
`pending` itself when `slot` is `NIL`, else the `prev` of the hook
`slot`), with the runs `rs` stacked from `at_` and the bits of the count
not yet examined below `2 ^ rs.length`: the inner loop and the merge leave
the stack `reduce bits rs` behind that link, and change no `next` outside
the runs and no hook outside the runs and `slot`. -/
theorem phase_spec (keys : Array UInt64) (pending : UInt32) (fm : Nat) :
    ∀ (rs : List (List Nat)) (cur : Array Link) (slot at_ bits : UInt32) (f2 : Nat),
    cur.size < 4294967296 → (flat rs).Nodup → (∀ x, x ∈ flat rs → x < cur.size) →
    Stk (nextOf cur) (prevOf cur) at_.toNat rs → bits.toNat < 2 ^ rs.length →
    rs.length < f2 → (flat rs).length < fm →
    ((slot = NIL ∧ at_ = pending) ∨
      (slot.toNat < cur.size ∧ slot.toNat ∉ flat rs ∧ prevOf cur slot.toNat = at_.toNat)) →
    ∃ out pend' p', sortPhase cur keys pending slot at_ bits f2 fm = some (out, pend') ∧
      out.size = cur.size ∧
      Stk (nextOf out) (prevOf out) p' (reduce (keyOf keys) bits.toNat rs) ∧
      (slot = NIL → pend'.toNat = p') ∧
      (slot ≠ NIL → pend' = pending ∧ prevOf out slot.toNat = p') ∧
      (∀ j, j ∉ flat rs → nextOf out j = nextOf cur j) ∧
      (∀ j, j ∉ flat rs → (slot = NIL ∨ j ≠ slot.toNat) →
        out.getD j default = cur.getD j default) := by
  intro rs
  induction rs with
  | nil =>
    intro cur slot at_ bits f2 hsz hnd hlt hstk hbits hf2 hfm hslot
    obtain ⟨f, rfl⟩ : ∃ f, f2 = f + 1 := ⟨f2 - 1, by omega⟩
    have hb0 : bits.toNat = 0 := by
      simp only [List.length_nil, Nat.pow_zero] at hbits
      omega
    obtain ⟨s1, s2⟩ := slot_facts hsz hslot
    refine ⟨cur, pending, at_.toNat, ?_, rfl, ?_, s1, fun hs => ⟨rfl, (s2 hs).2.2⟩,
      fun _ _ => rfl, fun _ _ _ => rfl⟩
    · rw [phase_even _ _ _ _ _ (by omega), branch_zero _ _ _ _ _ hb0]
    · rw [reduce_nil]
      exact hstk
  | cons r rs ih =>
    intro cur slot at_ bits f2 hsz hnd hlt hstk hbits hf2 hfm hslot
    simp only [List.length_cons] at hf2 hbits
    obtain ⟨f, rfl⟩ : ∃ f, f2 = f + 1 := ⟨f2 - 1, by omega⟩
    obtain ⟨s1, s2⟩ := slot_facts hsz hslot
    obtain ⟨hne, hrr, hs'⟩ := hstk
    have hat : at_.toNat ∈ r := run_mem hrr hne
    have hatf : at_.toNat ∈ flat (r :: rs) := List.mem_append_right _ hat
    have hatl : at_.toNat < cur.size := hlt _ hatf
    have hatN : at_ ≠ NIL := ne_NIL hatl hsz
    by_cases hodd : bits.toNat % 2 = 1
    · -- Skip the run `r`: the link to the next run is the `prev` of its head.
      have hnd' : (flat rs ++ r).Nodup := hnd
      have hnd2 := List.nodup_append.mp hnd'
      have hatn : at_.toNat ∉ flat rs := fun hm => hnd2.2.2 _ hm _ hat rfl
      obtain ⟨out, pend', p', e, hsize, hstk', h1, h2, hN, hG⟩ :=
        ih cur at_ (cur.getD at_.toNat default).prev (bits >>> (1 : UInt32)) f hsz hnd2.1
          (fun x hx => hlt x (List.mem_append_left _ hx)) hs'
          (by rw [shift_toNat]; rw [Nat.pow_succ] at hbits; omega) (by omega)
          (by
            have : (flat (r :: rs)).length = (flat rs).length + r.length := List.length_append
            omega)
          (Or.inr ⟨hatl, hatn, rfl⟩)
      obtain ⟨hpe, hpp⟩ := h2 hatN
      refine ⟨out, pend', at_.toNat, by rw [phase_odd _ _ _ _ _ hodd]; exact e, hsize, ?_, ?_, ?_,
        fun j hj => hN j (fun hm => hj (List.mem_append_left _ hm)),
        fun j hj _ => hG j (fun hm => hj (List.mem_append_left _ hm))
          (Or.inr (fun e => hj (by rw [e]; exact hatf)))⟩
      · rw [reduce_odd _ hodd]
        refine ⟨hne, run_congr r _ (fun x hx => hN x (fun hm => hnd2.2.2 _ hm _ hx rfl)) hrr, ?_⟩
        rw [hpp, shift_toNat] at *
        exact hstk'
      · intro hs
        rw [hpe]
        exact s1 hs
      · intro hs
        obtain ⟨hl, hnin, hps⟩ := s2 hs
        refine ⟨hpe, ?_⟩
        rw [← hps]
        exact prevOf_of_getD (hG _ (fun hm => hnin (List.mem_append_left _ hm))
          (Or.inr (fun e => hnin (by rw [e]; exact hatf))))
    · by_cases hb0 : bits.toNat = 0
      · refine ⟨cur, pending, at_.toNat, ?_, rfl, ?_, s1, fun hs => ⟨rfl, (s2 hs).2.2⟩,
          fun _ _ => rfl, fun _ _ _ => rfl⟩
        · rw [phase_even _ _ _ _ _ hodd, branch_zero _ _ _ _ _ hb0]
        · rw [hb0, reduce_zero]
          exact ⟨hne, hrr, hs'⟩
      · -- Merge the run reached with the run below it.
        cases rs with
        | nil =>
          simp only [List.length_nil, Nat.pow_zero, Nat.pow_succ] at hbits
          omega
        | cons older rest =>
          obtain ⟨ho, hro, hsr⟩ := hs'
          obtain ⟨k1, k2, k3, k4, k5⟩ := stack_facts hnd
          obtain ⟨out1, head, e, hsz1, hrun, hP1, hfr1⟩ :=
            merge_runs_spec keys (first := (cur.getD at_.toNat default).prev) (second := at_) hsz
              ho hne hro hrr k1 (fun x hx => hlt x (k3 x hx)) fm (by omega)
          have hmne : merge (keyOf keys) older r ≠ [] := merge_ne_nil _ _ ho
          have hh : head.toNat ∈ older ++ r := by
            have := run_mem hrun hmne
            rcases (mem_merge _ _ _ _).mp this with h | h
            · exact List.mem_append_left _ h
            · exact List.mem_append_right _ h
          have hhf : head.toNat ∈ flat (r :: older :: rest) := k3 _ hh
          have hhl : head.toNat < out1.size := by rw [hsz1]; exact hlt _ hhf
          have hbne : bits ≠ 0 := fun e => hb0 (by rw [e]; rfl)
          have hbr : sortBranch cur keys pending slot at_ bits fm =
              if slot = NIL then
                some (setPrev out1 head
                  (cur.getD (cur.getD at_.toNat default).prev.toNat default).prev, head)
              else
                some (setPrev (setPrev out1 head
                  (cur.getD (cur.getD at_.toNat default).prev.toNat default).prev) slot head,
                  pending) := by
            unfold sortBranch
            rw [if_pos hbne, e]
            rfl
          have hsr' : Stk (nextOf cur) (prevOf cur)
              (cur.getD (cur.getD at_.toNat default).prev.toNat default).prev.toNat rest := hsr
          generalize (cur.getD (cur.getD at_.toNat default).prev.toNat default).prev = below
            at hbr hsr'
          rw [phase_even _ _ _ _ _ hodd, hbr, reduce_merge _ hodd hb0]
          have hrest : ∀ x, x ∈ flat rest → nextOf out1 x = nextOf cur x ∧
              prevOf out1 x = prevOf cur x ∧ x ≠ head.toNat := fun x hx =>
            ⟨nextOf_of_getD (hfr1 x (k2 x hx)), hP1 x, fun e => k2 x hx (by rw [e]; exact hh)⟩
          by_cases hs : slot = NIL
          · rw [if_pos hs]
            refine ⟨_, head, head.toNat, rfl, by simpa using hsz1, ?_, fun _ => rfl,
              fun hc => absurd hs hc, fun j hj => ?_, fun j hj _ => ?_⟩
            · refine ⟨hmne, run_congr _ _ (fun x _ => nextOf_setPrev _ _ _ _) hrun, ?_⟩
              rw [prevOf_setPrev _ hhl, if_pos rfl]
              refine stk_congr rest _ (fun x hx => ?_) hsr'
              obtain ⟨a1, a2, a3⟩ := hrest x hx
              rw [nextOf_setPrev, prevOf_setPrev _ hhl, if_neg a3]
              exact ⟨a1, a2⟩
            · rw [nextOf_setPrev]
              exact nextOf_of_getD (hfr1 j (fun hm => hj (k3 j hm)))
            · rw [getD_setPrev (fun e => hj (by rw [e]; exact hhf))]
              exact hfr1 j (fun hm => hj (k3 j hm))
          · rw [if_neg hs]
            obtain ⟨hl, hnin, hps⟩ := s2 hs
            have hsh : slot.toNat ≠ head.toNat := fun e => hnin (by rw [e]; exact hhf)
            have hl1 : slot.toNat < (setPrev out1 head below).size := by
              rw [setPrev_size, hsz1]
              exact hl
            refine ⟨_, pending, head.toNat, rfl, by simpa using hsz1, ?_,
              fun hc => absurd hc hs, fun _ => ⟨rfl, by rw [prevOf_setPrev _ hl1, if_pos rfl]⟩,
              fun j hj => ?_, fun j hj hsl => ?_⟩
            · refine ⟨hmne, run_congr _ _ (fun x _ => by
                rw [nextOf_setPrev, nextOf_setPrev]) hrun, ?_⟩
              rw [prevOf_setPrev _ hl1, if_neg hsh.symm, prevOf_setPrev _ hhl, if_pos rfl]
              refine stk_congr rest _ (fun x hx => ?_) hsr'
              obtain ⟨a1, a2, a3⟩ := hrest x hx
              have a4 : x ≠ slot.toNat := fun e => hnin (by rw [← e]; exact k4 x hx)
              rw [nextOf_setPrev, nextOf_setPrev, prevOf_setPrev _ hl1, if_neg a4,
                prevOf_setPrev _ hhl, if_neg a3]
              exact ⟨a1, a2⟩
            · rw [nextOf_setPrev, nextOf_setPrev]
              exact nextOf_of_getD (hfr1 j (fun hm => hj (k3 j hm)))
            · have hjs : j ≠ slot.toNat := by
                rcases hsl with e | e
                · exact absurd e hs
                · exact e
              rw [getD_setPrev hjs, getD_setPrev (fun e => hj (by rw [e]; exact hhf))]
              exact hfr1 j (fun hm => hj (k3 j hm))

/-! ## The first loop of `list_sort` -/

/-- One iteration of the first loop of `list_sort`. -/
theorem sort_loop1_eq (cur : Array Link) (keys : Array UInt64) (list pending count : UInt32)
    (fuel : Nat) :
    list_sort.loop1 cur keys list pending count (fuel + 1) =
      if list ≠ NIL then
        (sortPhase cur keys pending NIL pending count fuel fuel).bind fun r =>
          list_sort.loop1 (setNext (setPrev r.1 list r.2) list NIL) keys
            (r.1.getD list.toNat default).next list (count + 1) fuel
      else some (cur, list, pending, count) := by
  rw [list_sort.loop1]
  by_cases h : list = NIL
  · simp [h]
  · have hc : (list != NIL) = true := by simpa using h
    rw [if_pos hc, if_pos h]
    unfold sortPhase sortBranch
    simp only [bind, Option.bind, pure]
    generalize list_sort.loop2 cur NIL pending count fuel = r2
    cases r2 with
    | none => rfl
    | some r =>
      obtain ⟨slot, at_, bits⟩ := r
      dsimp only
      by_cases hb : bits = 0
      · have hb' : ¬((bits != (0 : UInt32)) = true) := by simp [hb]
        rw [if_neg hb', if_neg (fun hc => hc hb)]
        rfl
      · have hb' : (bits != (0 : UInt32)) = true := by simpa using hb
        rw [if_pos hb', if_pos hb]
        generalize list_merge_runs cur keys (cur.getD at_.toNat default).prev at_ fuel = rm
        cases rm with
        | none => rfl
        | some m =>
          obtain ⟨head, out⟩ := m
          dsimp only
          by_cases hs : slot = NIL
          · have hs' : (slot == NIL) = true := by simpa using hs
            rw [if_pos hs', if_pos hs]
            rfl
          · have hs' : ¬((slot == NIL) = true) := by simpa using hs
            rw [if_neg hs', if_neg hs]
            rfl

theorem push_facts {x : Nat} {F R todo : List Nat} (hp : R.Perm F)
    (hnd : (F ++ x :: todo).Nodup) :
    ((R ++ [x]) ++ todo).Nodup ∧ (∀ z, z ∈ (R ++ [x]) ++ todo → z ∈ F ++ x :: todo) ∧
      x ∉ F ∧ x ∉ todo ∧ (∀ z, z ∈ todo → z ∉ F) ∧ (∀ z, z ∈ R → z ≠ x) := by
  have hm : ∀ z, z ∈ R ↔ z ∈ F := fun z => hp.mem_iff
  have hndR : R.Nodup := hp.nodup_iff.mpr (List.nodup_append.mp hnd).1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> hooks_tac

/-- **The first loop of `list_sort`.** From a NIL-terminated run `todo` at
`list` and the pending runs `rs` stacked from `pending`, with the count
equal to the number of elements already taken and its number of binary
digits equal to the number of pending runs: the loop returns with the
stack `feed todo` and changes no hook outside `M`. -/
theorem sort_loop1 (links : Array Link) (keys : Array UInt64) (M : List Nat)
    (hsz : links.size < 4294967296) (hM : ∀ x, x ∈ M → x < links.size) :
    ∀ (todo : List Nat) (rs : List (List Nat)) (cur : Array Link) (list pending count : UInt32)
      (fuel : Nat),
    cur.size = links.size → (∀ j, j ∉ M → cur.getD j default = links.getD j default) →
    (∀ x, x ∈ flat rs ++ todo → x ∈ M) → (flat rs ++ todo).Nodup →
    Run (nextOf cur) list.toNat todo → Stk (nextOf cur) (prevOf cur) pending.toNat rs →
    count.toNat = (flat rs).length → Depth (flat rs).length rs.length →
    (flat rs).length + 2 * todo.length + 2 ≤ fuel →
    ∃ out pend' cnt', list_sort.loop1 cur keys list pending count fuel =
        some (out, NIL, pend', cnt') ∧
      out.size = links.size ∧ (∀ j, j ∉ M → out.getD j default = links.getD j default) ∧
      Stk (nextOf out) (prevOf out) pend'.toNat (feed (keyOf keys) todo (flat rs).length rs) := by
  intro todo
  induction todo with
  | nil =>
    intro rs cur list pending count fuel hsize hframe hsub hnd hrun hstk hcnt hdep hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hl : list = NIL := UInt32.toNat_inj.mp hrun
    rw [sort_loop1_eq, if_neg (fun hc => hc hl), hl]
    exact ⟨cur, pending, count, rfl, hsize, hframe, hstk⟩
  | cons x todo ih =>
    intro rs cur list pending count fuel hsize hframe hsub hnd hrun hstk hcnt hdep hf
    simp only [List.length_cons] at hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hlx : list.toNat = x := hrun.1
    have hxM : x ∈ M := hsub x (by simp)
    have hxl : x < cur.size := by rw [hsize]; exact hM x hxM
    have hszc : cur.size < 4294967296 := by rw [hsize]; exact hsz
    have hl : list ≠ NIL := ne_NIL (hlx ▸ hxl) hszc
    have hperm := reduce_perm (keyOf keys) rs (flat rs).length
    obtain ⟨p1, p2, p3, p4, p5, p6⟩ := push_facts hperm hnd
    have hlen := length_le_of_bounded links.size (flat rs ++ x :: todo) hnd
      (fun j hj => hM j (hsub j hj))
    simp only [List.length_append, List.length_cons] at hlen
    have hk := depth_le hdep
    obtain ⟨out1, pend1, p', e, hsz1, hstk1, h1, _, hN1, hG1⟩ :=
      phase_spec keys pending f rs cur NIL pending count f hszc (List.nodup_append.mp hnd).1
        (fun z hz => by rw [hsize]; exact hM z (hsub z (List.mem_append_left _ hz))) hstk
        (by rw [hcnt]; exact hdep.1) (by omega) (by omega) (Or.inl ⟨rfl, rfl⟩)
    have hp1 : pend1.toNat = p' := h1 rfl
    rw [hcnt] at hstk1
    have hxl1 : list.toNat < out1.size := by rw [hsz1, hlx]; exact hxl
    have hxl2 : list.toNat < (setPrev out1 list pend1).size := by simpa using hxl1
    have hN2 : ∀ j, nextOf (setNext (setPrev out1 list pend1) list NIL) j =
        if j = x then nilN else nextOf out1 j := by
      intro j
      rw [nextOf_setNext _ hxl2, nextOf_setPrev, hlx, NIL_toNat]
    have hP2 : ∀ j, prevOf (setNext (setPrev out1 list pend1) list NIL) j =
        if j = x then p' else prevOf out1 j := by
      intro j
      rw [prevOf_setNext, prevOf_setPrev _ hxl1, hlx, hp1]
    have hc1 : (count + 1).toNat = count.toNat + 1 := by
      have h1 : (1 : UInt32).toNat = 1 := rfl
      rw [UInt32.toNat_add, h1]
      exact Nat.mod_eq_of_lt (by omega)
    have hfl : (flat ([x] :: reduce (keyOf keys) (flat rs).length rs)).length =
        (flat rs).length + 1 := by
      show (flat (reduce (keyOf keys) (flat rs).length rs) ++ [x]).length = _
      rw [List.length_append, hperm.length_eq]
      rfl
    obtain ⟨out, pend', cnt', e2, hsz2, hfr2, hstk2⟩ :=
      ih ([x] :: reduce (keyOf keys) (flat rs).length rs)
        (setNext (setPrev out1 list pend1) list NIL)
        (out1.getD list.toNat default).next list (count + 1) f
        (by simpa using hsz1.trans hsize)
        (fun j hj => by
          have hjx : j ≠ list.toNat := fun e => hj (by rw [e, hlx]; exact hxM)
          rw [getD_setNext hjx, getD_setPrev hjx,
            hG1 j (fun hm => hj (hsub j (List.mem_append_left _ hm))) (Or.inl rfl)]
          exact hframe j hj)
        (fun z hz => hsub z (p2 z hz)) p1
        (by
          rw [getD_next, hlx, hN1 x p3]
          refine run_congr todo _ (fun z hz => ?_) hrun.2
          rw [hN2, if_neg (fun e => p4 (by rw [← e]; exact hz)), hN1 z (p5 z hz)])
        (by
          refine ⟨by simp, ⟨hlx, by rw [hN2, if_pos rfl]; rfl⟩, ?_⟩
          rw [hlx, hP2, if_pos rfl]
          refine stk_congr _ _ (fun z hz => ?_) hstk1
          rw [hN2, hP2, if_neg (p6 z hz), if_neg (p6 z hz)]
          exact ⟨rfl, rfl⟩)
        (by rw [hc1, hcnt, hfl])
        (depth_push (keyOf keys) hdep x)
        (by rw [hfl]; omega)
    refine ⟨out, pend', cnt', ?_, hsz2, hfr2, ?_⟩
    · rw [sort_loop1_eq, if_pos hl, e]
      exact e2
    · rw [hfl] at hstk2
      exact hstk2

end Oak.Stdlib.Intrusive.ListSort
