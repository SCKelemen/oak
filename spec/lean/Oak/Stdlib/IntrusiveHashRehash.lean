import Oak.Stdlib.IntrusiveHashWalk

/-!
# Oak.Stdlib.IntrusiveHashRehash — the incremental rehash of the hash set

Universal theorems about `hash_rehash_step`, `hash_rehash_all` and the
`hash_split_*` forms of `stdlib/intrusive_hash.oak` and
`stdlib/intrusive_bulk.oak`, on the extraction.

## The invariant

`Split old new nodes cursor co cn`: both bucket arrays are a `Table` over
the same hook array (`co` the chains of `old`, `cn` those of `new`); every
bucket of `old` below the cursor is empty; and every hook in a chain of
`new` stores a hash whose bucket index in `old` is below the cursor. A
hook of `old` then has its old bucket index at or after the cursor
(`Split.old_ge`), so no hook is in both (`Split.disjoint`). The set is
`SMember co cn`: the hooks of either.

## What is proved

- `hash_rehash_step_spec`: from a `Split` at `cursor`, with fuel above
  `old.size + nodes.size`, the step returns a cursor `c'` and a `Split` at
  `c'` with the same members and the same stored hashes; when
  `cursor ≤ old.size`, `c'` is `min old.size (cursor + budget)`. The inner
  loop is proved over the hooks still to move as a chain of `next` links
  only (`NChain`): their `prev` links are stale once the first has moved.
  Its step bound never ends it early.
- `hash_rehash_all_spec`: from a `Table` on `old` and an empty `Table` on
  `new`, the result is a `Table` on `new` with exactly the members of
  `old`, and `old` is an empty `Table`.
- `hash_split_find_spec`, `hash_split_insert_spec`,
  `hash_split_insert_unique_spec`, `hash_split_erase_spec`: on a `Split`
  the split forms are lookup, insertion, unique insertion and erasure on
  `SMember`, and keep the `Split` at the same cursor.
- `hash_insert_frame`, `hash_erase_frame`: `hash_insert` and `hash_erase`
  with the links they leave unchanged (`Table.frame` carries a second
  table over the same hooks across them).
- `try_erase_wrong_array_refused` (evaluated by the kernel): during a
  rehash, `hash_try_erase` given `old` for a hook that has moved to `new`
  returns `Err NotLinked` and changes nothing; given `new` it erases the
  hook. There is no safe-mode split form.
- `rehash_into_empty_loses` (evaluated by the kernel): an empty `new` is
  not rejected.
-/

namespace Oak.Stdlib.Intrusive.HashSet

open Oak.Stdlib.Intrusive
open Oak.Stdlib.Intrusive.Heap (upd upd_apply add1)

/-! ## Frames -/

/-- A table survives any change of the hooks that keeps the size, the
hashes and the links of its members. -/
theorem Table.frame {buckets : Array UInt32} {nodes nodes' : Array HashNode} {ch : Nat → List Nat}
    (t : Table buckets nodes ch) (hs : nodes'.size = nodes.size) (hH : Hs nodes' = Hs nodes)
    (hl : ∀ y, Member ch y → Nx nodes' y = Nx nodes y ∧ Pv nodes' y = Pv nodes y) :
    Table buckets nodes' ch := by
  refine ⟨t.bpos, t.bsz, by rw [hs]; exact t.nsz, ?_, ?_, t.out⟩
  · intro b hb
    rw [hs]
    exact Chain.congr (fun y hy => hl y ⟨b, hy⟩) (t.chain b hb)
  · intro b hb x hx
    rw [hH]
    exact t.home b hb x hx

/-- The effect of inserting hook `i`: the table gains it at the head of
its bucket; hashes and sizes are kept; no `next` link other than that of
`i` changes, and no `prev` link of a hook outside the table other than
that of `i`. -/
def InsEff (buckets : Array UInt32) (nodes : Array HashNode) (ch : Nat → List Nat) (i : Nat)
    (buckets' : Array UInt32) (nodes' : Array HashNode) : Prop :=
  Table buckets' nodes' (upd ch (ix buckets (Hs nodes i)) (i :: ch (ix buckets (Hs nodes i)))) ∧
  Hs nodes' = Hs nodes ∧ buckets'.size = buckets.size ∧ nodes'.size = nodes.size ∧
  (∀ y, y ≠ i → Nx nodes' y = Nx nodes y) ∧
  (∀ y, y ≠ i → ¬ Member ch y → Pv nodes' y = Pv nodes y)

/-- `hash_insert` with its frame. -/
theorem hash_insert_frame {buckets : Array UInt32} {nodes : Array HashNode} {ch : Nat → List Nat}
    {i : UInt32} (t : Table buckets nodes ch) (hi : i.toNat < nodes.size)
    (hout : ∀ b, i.toNat ∉ ch b) (fuel : Nat) :
    ∃ buckets' nodes', hash_insert buckets nodes i fuel = some ((), buckets', nodes') ∧
      InsEff buckets nodes ch i.toNat buckets' nodes' := by
  have hb0 := ix_lt t.bpos t.bsz (Hs nodes i.toNat)
  have hhead : Bk buckets (ix buckets (Hs nodes i.toNat)) ≠ NILn →
      Bk buckets (ix buckets (Hs nodes i.toNat)) ∈ ch (ix buckets (Hs nodes i.toNat)) := by
    intro c
    obtain ⟨rest, he⟩ := (t.chain _ hb0).head_ne c
    rw [he]; simp
  obtain ⟨b', n', e, tt, eH, sb, sn⟩ := hash_insert_spec t hi hout fuel
  obtain ⟨b2, n2, e2, _, eN, eP, _, _, _⟩ := hash_insert_eq buckets nodes i fuel hi hb0
    (fun c => (t.mem (hhead c)).2.2)
  have hn : n2 = n' := congrArg (fun p => p.2.2) (Option.some.inj (e2.symm.trans e))
  rw [hn] at eN eP
  refine ⟨b', n', e, tt, eH, sb, sn, ?_, ?_⟩
  · intro y hy
    rw [eN]
    simp [hy]
  · intro y hy hm
    rw [eP]
    by_cases hh : Bk buckets (ix buckets (Hs nodes i.toNat)) = NILn
    · rw [if_pos hh]
      simp [hy]
    · have hyh : y ≠ Bk buckets (ix buckets (Hs nodes i.toNat)) :=
        fun c => hm ⟨_, by rw [c]; exact hhead hh⟩
      rw [if_neg hh]
      simp [hy, hyh]

/-- `hash_insert_unique` with its frame. -/
theorem hash_insert_unique_frame {buckets : Array UInt32} {nodes : Array HashNode}
    {ch : Nat → List Nat} {i : UInt32} (t : Table buckets nodes ch) (hi : i.toNat < nodes.size)
    (hout : ∀ b, i.toNat ∉ ch b) {fuel : Nat} (hf : nodes.size < fuel) :
    ∃ r buckets' nodes', hash_insert_unique buckets nodes i fuel = some (r, buckets', nodes') ∧
      ((r = i ∧ (∀ y, Member ch y → Hs nodes y ≠ Hs nodes i.toNat) ∧
          InsEff buckets nodes ch i.toNat buckets' nodes') ∨
        (Member ch r.toNat ∧ Hs nodes r.toNat = Hs nodes i.toNat ∧
          buckets' = buckets ∧ nodes' = nodes)) := by
  obtain ⟨r, e, hr⟩ := hash_find_member t (Hs nodes i.toNat) hf
  have e' : hash_find buckets nodes (nodes.getD i.toNat (default : HashNode)).hash fuel
      = some (r, buckets, nodes) := e
  unfold hash_insert_unique
  simp only [e', bind, Option.bind, pure]
  rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [if_neg (by rw [bne_iff_ne]; exact fun c => c h1)]
    obtain ⟨b', n', e2, eff⟩ := hash_insert_frame t hi hout fuel
    simp only [e2]
    exact ⟨_, _, _, rfl, Or.inl ⟨rfl, h2, eff⟩⟩
  · have hne : r ≠ NIL := by
      intro c
      obtain ⟨b, hb⟩ := h1
      have := (t.mem hb).2.2
      have hh := (nil_iff r).mp c
      have := t.nsz
      unfold NILn at hh
      omega
    rw [if_pos (by rw [bne_iff_ne]; exact hne)]
    exact ⟨_, _, _, rfl, Or.inr ⟨h1, h2, rfl, rfl⟩⟩

/-- `hash_erase` with its frame: no link of a hook outside the table
changes. -/
theorem hash_erase_frame {buckets : Array UInt32} {nodes : Array HashNode} {ch : Nat → List Nat}
    {i : UInt32} {b0 : Nat} (t : Table buckets nodes ch) (hin : i.toNat ∈ ch b0) (fuel : Nat) :
    ∃ buckets' nodes' pre post, hash_erase buckets nodes i fuel = some ((), buckets', nodes') ∧
      ch b0 = pre ++ i.toNat :: post ∧
      Table buckets' nodes' (upd ch b0 (pre ++ post)) ∧
      Hs nodes' = Hs nodes ∧ Pv nodes' i.toNat = i.toNat ∧
      buckets'.size = buckets.size ∧ nodes'.size = nodes.size ∧
      (∀ y, ¬ Member ch y → Nx nodes' y = Nx nodes y ∧ Pv nodes' y = Pv nodes y) := by
  obtain ⟨hb0, hix, hi⟩ := t.mem hin
  obtain ⟨b', n', pre, post, e, he, tt, eH, ePi, sb, sn⟩ := hash_erase_spec t hin fuel
  have c0 := t.chain b0 hb0
  rw [he] at c0
  have suf := c0.suffix
  have hN : Nx nodes i.toNat = NILn ∨ Member ch (Nx nodes i.toNat) := by
    cases post with
    | nil => exact Or.inl suf
    | cons z zs =>
      right
      refine ⟨b0, ?_⟩
      rw [he, suf.1]
      simp
  have hP : Pv nodes i.toNat = NILn ∨ Member ch (Pv nodes i.toNat) := by
    rcases c0.prev_at with ⟨_, e1⟩ | ⟨_, e1⟩
    · exact Or.inl e1
    · right
      refine ⟨b0, ?_⟩
      rw [he]
      simp [e1]
  have hp : Pv nodes i.toNat ≠ NILn → Pv nodes i.toNat < nodes.size := by
    intro c
    rcases hP with e1 | ⟨b, hb⟩
    · exact absurd e1 c
    · exact (t.mem hb).2.2
  have hn : Nx nodes i.toNat ≠ NILn → Nx nodes i.toNat < nodes.size := by
    intro c
    rcases hN with e1 | ⟨b, hb⟩
    · exact absurd e1 c
    · exact (t.mem hb).2.2
  obtain ⟨b2, n2, e2, _, eN, eP, _, _, _⟩ := hash_erase_eq buckets nodes i fuel hi
    (by rw [hix]; exact hb0) hp hn
  have hnn : n2 = n' := congrArg (fun p => p.2.2) (Option.some.inj (e2.symm.trans e))
  rw [hnn] at eN eP
  refine ⟨b', n', pre, post, e, he, tt, eH, ePi, sb, sn, ?_⟩
  intro y hy
  have hyi : y ≠ i.toNat := fun c => hy ⟨b0, by rw [c]; exact hin⟩
  constructor
  · rw [eN]
    by_cases c : Pv nodes i.toNat = NILn
    · rw [if_pos c]
    · rw [if_neg c]
      have hyp : y ≠ Pv nodes i.toNat := by
        intro c2
        rcases hP with e1 | e1
        · exact c e1
        · exact hy (by rw [c2]; exact e1)
      simp [hyp]
  · rw [eP]
    by_cases c : Nx nodes i.toNat = NILn
    · rw [if_pos c]
      simp [hyi]
    · rw [if_neg c]
      have hyn : y ≠ Nx nodes i.toNat := by
        intro c2
        rcases hN with e1 | e1
        · exact c e1
        · exact hy (by rw [c2]; exact e1)
      simp [hyi, hyn]

/-! ## The invariant of a set in the middle of a rehash -/

/-- The set during an incremental rehash: two tables over the same hooks,
the buckets of `old` below the cursor empty, and every hook of `new` with
an old bucket index below the cursor. -/
structure Split (old new : Array UInt32) (nodes : Array HashNode) (cursor : Nat)
    (co cn : Nat → List Nat) : Prop where
  told : Table old nodes co
  tnew : Table new nodes cn
  moved : ∀ b, b < cursor → co b = []
  below : ∀ b, ∀ x ∈ cn b, ix old (Hs nodes x) < cursor

/-- The members of a set in the middle of a rehash. -/
def SMember (co cn : Nat → List Nat) (x : Nat) : Prop := Member co x ∨ Member cn x

section
variable {old new : Array UInt32} {nodes : Array HashNode} {cursor : Nat} {co cn : Nat → List Nat}

/-- A hook still in `old` has its old bucket index at or after the cursor. -/
theorem Split.old_ge (s : Split old new nodes cursor co cn) {x : Nat} (hx : Member co x) :
    cursor ≤ ix old (Hs nodes x) := by
  obtain ⟨b, hb⟩ := hx
  have hm := s.told.mem hb
  rw [hm.2.1]
  apply Classical.byContradiction
  intro c
  rw [s.moved b (by omega)] at hb
  cases hb

theorem Split.new_lt (s : Split old new nodes cursor co cn) {x : Nat} (hx : Member cn x) :
    ix old (Hs nodes x) < cursor := by
  obtain ⟨b, hb⟩ := hx
  exact s.below b x hb

/-- No hook is in both arrays. -/
theorem Split.disjoint (s : Split old new nodes cursor co cn) {x : Nat} (h1 : Member co x)
    (h2 : Member cn x) : False := by
  have := s.old_ge h1
  have := s.new_lt h2
  omega

/-- A table and an empty table over the same hooks are a rehash at
cursor 0. -/
theorem Split.start (t : Table old nodes co) (tn : Table new nodes (fun _ => [])) :
    Split old new nodes 0 co (fun _ => []) :=
  ⟨t, tn, fun b hb => absurd hb (Nat.not_lt_zero _), fun b x hx => by cases hx⟩

/-- When the cursor has reached the end, `old` is empty. -/
theorem Split.done (s : Split old new nodes cursor co cn) (h : old.size ≤ cursor) :
    ∀ b, co b = [] := by
  intro b
  by_cases hb : b < old.size
  · exact s.moved b (by omega)
  · exact s.told.out b (by omega)

/-- Inserting into `old` a hook whose old bucket is at or after the
cursor. -/
theorem Split.insert_old (s : Split old new nodes cursor co cn) {i : Nat} {old' : Array UInt32}
    {nodes' : Array HashNode} (hc : cursor ≤ ix old (Hs nodes i)) (hni : ¬ SMember co cn i)
    (h : InsEff old nodes co i old' nodes') :
    Split old' new nodes' cursor (upd co (ix old (Hs nodes i)) (i :: co (ix old (Hs nodes i)))) cn ∧
    ∀ x, SMember (upd co (ix old (Hs nodes i)) (i :: co (ix old (Hs nodes i)))) cn x
      ↔ x = i ∨ SMember co cn x := by
  obtain ⟨tt, eH, so, sn, fN, fP⟩ := h
  refine ⟨⟨tt, ?_, ?_, ?_⟩, ?_⟩
  · refine s.tnew.frame sn eH ?_
    intro y hy
    have hyi : y ≠ i := fun c => hni (Or.inr (by rw [← c]; exact hy))
    exact ⟨fN y hyi, fP y hyi (fun c => s.disjoint c hy)⟩
  · intro b hb
    have : b ≠ ix old (Hs nodes i) := by omega
    simp only [upd_apply, this, ↓reduceIte]
    exact s.moved b hb
  · intro b x hx
    rw [eH, ix_congr so]
    exact s.below b x hx
  · intro x
    unfold SMember
    rw [member_insert]
    exact or_assoc

/-- Inserting into `new` a hook whose old bucket is below the cursor. -/
theorem Split.insert_new (s : Split old new nodes cursor co cn) {i : Nat} {new' : Array UInt32}
    {nodes' : Array HashNode} (hc : ix old (Hs nodes i) < cursor) (hni : ¬ SMember co cn i)
    (h : InsEff new nodes cn i new' nodes') :
    Split old new' nodes' cursor co (upd cn (ix new (Hs nodes i)) (i :: cn (ix new (Hs nodes i)))) ∧
    ∀ x, SMember co (upd cn (ix new (Hs nodes i)) (i :: cn (ix new (Hs nodes i)))) x
      ↔ x = i ∨ SMember co cn x := by
  obtain ⟨tt, eH, so, sn, fN, fP⟩ := h
  refine ⟨⟨?_, tt, s.moved, ?_⟩, ?_⟩
  · refine s.told.frame sn eH ?_
    intro y hy
    have hyi : y ≠ i := fun c => hni (Or.inl (by rw [← c]; exact hy))
    exact ⟨fN y hyi, fP y hyi (fun c => s.disjoint hy c)⟩
  · intro b x hx
    rw [eH]
    rcases (member_insert cn _ i x).mp ⟨b, hx⟩ with c | c
    · rw [c]; exact hc
    · exact s.new_lt c
  · intro x
    unfold SMember
    rw [member_insert]
    exact or_left_comm

/-- A hash whose old bucket is at or after the cursor is stored by no hook
of `new`; one whose old bucket is below it by no hook of `old`. -/
theorem Split.hash_old (s : Split old new nodes cursor co cn) {hash : UInt64}
    (hc : cursor ≤ ix old hash) : ∀ y, Member cn y → Hs nodes y ≠ hash := by
  intro y hy c
  have := s.new_lt hy
  rw [c] at this
  omega

theorem Split.hash_new (s : Split old new nodes cursor co cn) {hash : UInt64}
    (hc : ix old hash < cursor) : ∀ y, Member co y → Hs nodes y ≠ hash := by
  intro y hy c
  have := s.old_ge hy
  rw [c] at this
  omega

end

/-! ## The split forms -/

/-- `hash_split_find` on a set in the middle of a rehash: a member that
stores the hash exactly when one exists, `NIL` otherwise; nothing
changes. -/
theorem hash_split_find_spec {old new : Array UInt32} {nodes : Array HashNode}
    {co cn : Nat → List Nat} {cursor : UInt32} (s : Split old new nodes cursor.toNat co cn)
    (hash : UInt64) {fuel : Nat} (hf : nodes.size < fuel) :
    ∃ r, hash_split_find old new nodes cursor hash fuel = some (r, old, new, nodes) ∧
      ((r = NIL ∧ ∀ y, SMember co cn y → Hs nodes y ≠ hash) ∨
        (SMember co cn r.toNat ∧ Hs nodes r.toNat = hash)) := by
  unfold hash_split_find hash_bucket
  simp only [bind, Option.bind, pure]
  by_cases hc : cursor.toNat ≤ ix old hash
  · have k : decide (((hash.toUInt32) &&& ((old.size.toUInt32) - (1 : UInt32))) >= cursor)
        = true := by
      rw [decide_eq_true_eq, ge_iff_le, UInt32.le_iff_toNat_le]; exact hc
    obtain ⟨r, e, hr⟩ := hash_find_member s.told hash hf
    rw [if_pos k, e]
    refine ⟨r, rfl, ?_⟩
    rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      refine ⟨h1, ?_⟩
      rintro y (hy | hy)
      · exact h2 y hy
      · exact s.hash_old hc y hy
    · exact Or.inr ⟨Or.inl h1, h2⟩
  · have k : ¬ decide (((hash.toUInt32) &&& ((old.size.toUInt32) - (1 : UInt32))) >= cursor)
        = true := by
      rw [decide_eq_true_eq, ge_iff_le, UInt32.le_iff_toNat_le]; exact hc
    obtain ⟨r, e, hr⟩ := hash_find_member s.tnew hash hf
    rw [if_neg k, e]
    refine ⟨r, rfl, ?_⟩
    rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      refine ⟨h1, ?_⟩
      rintro y (hy | hy)
      · exact s.hash_new (by omega) y hy
      · exact h2 y hy
    · exact Or.inr ⟨Or.inr h1, h2⟩

/-- `hash_split_insert` of a hook that is in range and in neither array:
the set gains exactly the hook and stays a rehash at the same cursor. -/
theorem hash_split_insert_spec {old new : Array UInt32} {nodes : Array HashNode}
    {co cn : Nat → List Nat} {cursor : UInt32} (s : Split old new nodes cursor.toNat co cn)
    {i : UInt32} (hi : i.toNat < nodes.size) (hout : ¬ SMember co cn i.toNat) (fuel : Nat) :
    ∃ old' new' nodes' co' cn',
      hash_split_insert old new nodes cursor i fuel = some ((), old', new', nodes') ∧
      Split old' new' nodes' cursor.toNat co' cn' ∧
      (∀ x, SMember co' cn' x ↔ x = i.toNat ∨ SMember co cn x) ∧
      Hs nodes' = Hs nodes ∧ old'.size = old.size ∧ new'.size = new.size ∧
      nodes'.size = nodes.size := by
  unfold hash_split_insert hash_bucket
  simp only [bind, Option.bind, pure]
  by_cases hc : cursor.toNat ≤ ix old (Hs nodes i.toNat)
  · have k : decide (((nodes.getD i.toNat (default : HashNode)).hash.toUInt32 &&&
        ((old.size.toUInt32) - (1 : UInt32))) >= cursor) = true := by
      rw [decide_eq_true_eq, ge_iff_le, UInt32.le_iff_toNat_le]; exact hc
    obtain ⟨o', n', e, eff⟩ := hash_insert_frame s.told hi (fun b c => hout (Or.inl ⟨b, c⟩)) fuel
    obtain ⟨s', hm⟩ := s.insert_old hc hout eff
    rw [if_pos k, e]
    exact ⟨o', new, n', _, _, rfl, s', hm, eff.2.1, eff.2.2.1, rfl, eff.2.2.2.1⟩
  · have k : ¬ decide (((nodes.getD i.toNat (default : HashNode)).hash.toUInt32 &&&
        ((old.size.toUInt32) - (1 : UInt32))) >= cursor) = true := by
      rw [decide_eq_true_eq, ge_iff_le, UInt32.le_iff_toNat_le]; exact hc
    obtain ⟨b', n', e, eff⟩ := hash_insert_frame s.tnew hi (fun b c => hout (Or.inr ⟨b, c⟩)) fuel
    obtain ⟨s', hm⟩ := s.insert_new (by omega) hout eff
    rw [if_neg k, e]
    exact ⟨old, b', n', _, _, rfl, s', hm, eff.2.1, rfl, eff.2.2.1, eff.2.2.2.1⟩

/-- `hash_split_insert_unique` of a hook that is in range and in neither
array: inserted and returned when no member stores its hash; otherwise a
member with that hash is returned and nothing changes. -/
theorem hash_split_insert_unique_spec {old new : Array UInt32} {nodes : Array HashNode}
    {co cn : Nat → List Nat} {cursor : UInt32} (s : Split old new nodes cursor.toNat co cn)
    {i : UInt32} (hi : i.toNat < nodes.size) (hout : ¬ SMember co cn i.toNat) {fuel : Nat}
    (hf : nodes.size < fuel) :
    ∃ r old' new' nodes',
      hash_split_insert_unique old new nodes cursor i fuel = some (r, old', new', nodes') ∧
      ((r = i ∧ (∀ y, SMember co cn y → Hs nodes y ≠ Hs nodes i.toNat) ∧ ∃ co' cn',
          Split old' new' nodes' cursor.toNat co' cn' ∧
          (∀ x, SMember co' cn' x ↔ x = i.toNat ∨ SMember co cn x) ∧
          Hs nodes' = Hs nodes ∧ old'.size = old.size ∧ new'.size = new.size ∧
          nodes'.size = nodes.size) ∨
        (SMember co cn r.toNat ∧ Hs nodes r.toNat = Hs nodes i.toNat ∧
          old' = old ∧ new' = new ∧ nodes' = nodes)) := by
  unfold hash_split_insert_unique hash_bucket
  simp only [bind, Option.bind, pure]
  by_cases hc : cursor.toNat ≤ ix old (Hs nodes i.toNat)
  · have k : decide (((nodes.getD i.toNat (default : HashNode)).hash.toUInt32 &&&
        ((old.size.toUInt32) - (1 : UInt32))) >= cursor) = true := by
      rw [decide_eq_true_eq, ge_iff_le, UInt32.le_iff_toNat_le]; exact hc
    obtain ⟨r, o', n', e, hr⟩ := hash_insert_unique_frame s.told hi
      (fun b c => hout (Or.inl ⟨b, c⟩)) hf
    rw [if_pos k, e]
    refine ⟨r, o', new, n', rfl, ?_⟩
    rcases hr with ⟨h1, h2, eff⟩ | ⟨h1, h2, h3, h4⟩
    · left
      obtain ⟨s', hm⟩ := s.insert_old hc hout eff
      refine ⟨h1, ?_, _, _, s', hm, eff.2.1, eff.2.2.1, rfl, eff.2.2.2.1⟩
      rintro y (hy | hy)
      · exact h2 y hy
      · exact s.hash_old hc y hy
    · exact Or.inr ⟨Or.inl h1, h2, h3, rfl, h4⟩
  · have k : ¬ decide (((nodes.getD i.toNat (default : HashNode)).hash.toUInt32 &&&
        ((old.size.toUInt32) - (1 : UInt32))) >= cursor) = true := by
      rw [decide_eq_true_eq, ge_iff_le, UInt32.le_iff_toNat_le]; exact hc
    obtain ⟨r, b', n', e, hr⟩ := hash_insert_unique_frame s.tnew hi
      (fun b c => hout (Or.inr ⟨b, c⟩)) hf
    rw [if_neg k, e]
    refine ⟨r, old, b', n', rfl, ?_⟩
    rcases hr with ⟨h1, h2, eff⟩ | ⟨h1, h2, h3, h4⟩
    · left
      obtain ⟨s', hm⟩ := s.insert_new (by omega) hout eff
      refine ⟨h1, ?_, _, _, s', hm, eff.2.1, rfl, eff.2.2.1, eff.2.2.2.1⟩
      rintro y (hy | hy)
      · exact s.hash_new (by omega) y hy
      · exact h2 y hy
    · exact Or.inr ⟨Or.inr h1, h2, rfl, h3, h4⟩

/-- `hash_split_erase` of a member: the set loses exactly the hook, stays
a rehash at the same cursor, and the hook is left unlinked. -/
theorem hash_split_erase_spec {old new : Array UInt32} {nodes : Array HashNode}
    {co cn : Nat → List Nat} {cursor : UInt32} (s : Split old new nodes cursor.toNat co cn)
    {i : UInt32} (hin : SMember co cn i.toNat) (fuel : Nat) :
    ∃ old' new' nodes' co' cn',
      hash_split_erase old new nodes cursor i fuel = some ((), old', new', nodes') ∧
      Split old' new' nodes' cursor.toNat co' cn' ∧
      (∀ x, SMember co' cn' x ↔ x ≠ i.toNat ∧ SMember co cn x) ∧
      Hs nodes' = Hs nodes ∧ Pv nodes' i.toNat = i.toNat ∧ old'.size = old.size ∧
      new'.size = new.size ∧ nodes'.size = nodes.size := by
  unfold hash_split_erase hash_bucket
  simp only [bind, Option.bind, pure]
  rcases hin with hin | hin
  · have hc := s.old_ge hin
    have k : decide (((nodes.getD i.toNat (default : HashNode)).hash.toUInt32 &&&
        ((old.size.toUInt32) - (1 : UInt32))) >= cursor) = true := by
      rw [decide_eq_true_eq, ge_iff_le, UInt32.le_iff_toNat_le]; exact hc
    obtain ⟨b0, hb⟩ := hin
    obtain ⟨o', n', pre, post, e, he, tt, eH, eP, so, sn, fr⟩ := hash_erase_frame s.told hb fuel
    have hb0 : ix old (Hs nodes i.toNat) = b0 := (s.told.mem hb).2.1
    rw [if_pos k, e]
    refine ⟨o', new, n', upd co b0 (pre ++ post), cn, rfl, ⟨tt, ?_, ?_, ?_⟩, ?_, eH, eP, so, rfl, sn⟩
    · exact s.tnew.frame sn eH (fun y hy => fr y (fun c => s.disjoint c hy))
    · intro b hbc
      have : b ≠ b0 := by omega
      simp only [upd_apply, this, ↓reduceIte]
      exact s.moved b hbc
    · intro b x hx
      rw [eH, ix_congr so]
      exact s.below b x hx
    · intro x
      unfold SMember
      rw [member_erase s.told he]
      constructor
      · rintro (⟨h1, h2⟩ | h)
        · exact ⟨h1, Or.inl h2⟩
        · exact ⟨fun c => s.disjoint ⟨b0, hb⟩ (by rw [← c]; exact h), Or.inr h⟩
      · rintro ⟨h1, h2 | h2⟩
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr h2
  · have hc := s.new_lt hin
    have k : ¬ decide (((nodes.getD i.toNat (default : HashNode)).hash.toUInt32 &&&
        ((old.size.toUInt32) - (1 : UInt32))) >= cursor) = true := by
      rw [decide_eq_true_eq, ge_iff_le, UInt32.le_iff_toNat_le]
      exact fun c => by have : cursor.toNat ≤ ix old (Hs nodes i.toNat) := c; omega
    obtain ⟨b0, hb⟩ := hin
    obtain ⟨b', n', pre, post, e, he, tt, eH, eP, sb, sn, fr⟩ := hash_erase_frame s.tnew hb fuel
    rw [if_neg k, e]
    refine ⟨old, b', n', co, upd cn b0 (pre ++ post), rfl, ⟨?_, tt, s.moved, ?_⟩, ?_, eH, eP, rfl,
      sb, sn⟩
    · exact s.told.frame sn eH (fun y hy => fr y (fun c => s.disjoint hy c))
    · intro b x hx
      rw [eH]
      exact s.new_lt ((member_erase s.tnew he x).mp ⟨b, hx⟩).2
    · intro x
      unfold SMember
      rw [member_erase s.tnew he]
      constructor
      · rintro (h | ⟨h1, h2⟩)
        · exact ⟨fun c => s.disjoint (by rw [← c]; exact h) ⟨b0, hb⟩, Or.inl h⟩
        · exact ⟨h1, Or.inr h2⟩
      · rintro ⟨h1, h2 | h2⟩
        · exact Or.inl h2
        · exact Or.inr ⟨h1, h2⟩

/-! ## `hash_rehash_step` -/

/-- A chain of `next` links only. -/
def NChain (Nx : Nat → Nat) (m : Nat) : Nat → List Nat → Prop
  | x, [] => x = NILn
  | x, y :: ys => x = y ∧ y < m ∧ NChain Nx m (Nx y) ys

theorem Chain.next {Nx Pv : Nat → Nat} {m : Nat} : ∀ {xs : List Nat} {p x : Nat},
    Chain Nx Pv m p x xs → NChain Nx m x xs := by
  intro xs
  induction xs with
  | nil => intro _ _ h; exact h
  | cons z zs ih => intro p x h; exact ⟨h.1, h.2.1, ih h.2.2.2⟩

theorem NChain.congr {Nx Nx' : Nat → Nat} {m : Nat} : ∀ {xs : List Nat} {x : Nat},
    (∀ y ∈ xs, Nx' y = Nx y) → NChain Nx m x xs → NChain Nx' m x xs := by
  intro xs
  induction xs with
  | nil => intro _ _ h; exact h
  | cons z zs ih =>
    intro x hc h
    obtain ⟨hx, hz, ht⟩ := h
    refine ⟨hx, hz, ?_⟩
    rw [hc z (by simp)]
    exact ih (fun y hy => hc y (by simp [hy])) ht

/-- The inner loop of `hash_rehash_step`: the hooks `rem` still linked by
`next` from `x`, none of them in `new`, all move into `new`; no link of
any other hook outside `new` changes. -/
theorem rehash_loop2 (bound : UInt32) :
    ∀ (rem : List Nat) (new : Array UInt32) (nodes : Array HashNode) (cn : Nat → List Nat)
      (x steps : UInt32) (fuel : Nat),
    Table new nodes cn → bound.toNat = nodes.size →
    NChain (Nx nodes) nodes.size x.toNat rem → rem.Nodup → (∀ y ∈ rem, ¬ Member cn y) →
    steps.toNat + rem.length ≤ bound.toNat → rem.length < fuel →
    ∃ new' nodes' x' steps' cn',
      hash_rehash_step.loop2 new nodes bound x steps fuel = some (new', nodes', x', steps') ∧
      Table new' nodes' cn' ∧ (∀ y, Member cn' y ↔ y ∈ rem ∨ Member cn y) ∧
      Hs nodes' = Hs nodes ∧ new'.size = new.size ∧ nodes'.size = nodes.size ∧
      (∀ y, y ∉ rem → ¬ Member cn y → Nx nodes' y = Nx nodes y ∧ Pv nodes' y = Pv nodes y) := by
  intro rem
  induction rem with
  | nil =>
    intro new nodes cn x steps fuel t _ h _ _ _ hf
    cases fuel with
    | zero => simp at hf
    | succ fuel =>
      have hx : x = NIL := (nil_iff x).mpr h
      rw [hash_rehash_step.loop2, if_neg (by simp [hx])]
      exact ⟨new, nodes, x, steps, cn, rfl, t, fun y => by simp, rfl, rfl, rfl,
        fun _ _ _ => ⟨rfl, rfl⟩⟩
  | cons y ys ih =>
    intro new nodes cn x steps fuel t hbd h hnd hnot hst hf
    cases fuel with
    | zero => simp at hf
    | succ fuel =>
      obtain ⟨hxy, hy, ht⟩ := h
      subst hxy
      simp only [List.length_cons] at hst hf
      have nd := List.nodup_cons.mp hnd
      have hx : x ≠ NIL := by
        intro c
        have := (nil_iff x).mp c
        have := t.nsz
        unfold NILn at *
        omega
      have hlt : steps < bound := by rw [UInt32.lt_iff_toNat_lt]; omega
      have k : ((x != NIL) && (decide (steps < bound))) = true := by
        simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
        exact ⟨hx, hlt⟩
      rw [hash_rehash_step.loop2, if_pos k]
      dsimp only
      have hb32 := bound.toNat_lt
      have e1 : (steps + (1 : UInt32)).toNat = steps.toNat + 1 := add1 _ (by omega)
      obtain ⟨new1, nodes1, e, eff⟩ := hash_insert_frame t (i := x) hy
        (fun b c => hnot x.toNat (by simp) ⟨b, c⟩) fuel
      obtain ⟨t1, eH, sb, sn, fN, fP⟩ := eff
      simp only [e, bind, Option.bind]
      have hch1 : NChain (Nx nodes1) nodes1.size
          (nodes.getD x.toNat (default : HashNode)).next.toNat ys := by
        rw [sn]
        exact NChain.congr (fun z hz => fN z (fun c => nd.1 (by rw [← c]; exact hz))) ht
      have hnot1 : ∀ z ∈ ys, ¬ Member (upd cn (ix new (Hs nodes x.toNat))
          (x.toNat :: cn (ix new (Hs nodes x.toNat)))) z := by
        intro z hz hm
        rcases (member_insert cn _ _ z).mp hm with c | c
        · exact nd.1 (by rw [← c]; exact hz)
        · exact hnot z (by simp [hz]) c
      obtain ⟨new', nodes', x', steps', cn', e2, t2, hm2, eH2, sb2, sn2, fr2⟩ := ih new1 nodes1 _
        (nodes.getD x.toNat (default : HashNode)).next (steps + (1 : UInt32)) fuel t1
        (by rw [sn]; exact hbd) hch1 nd.2 hnot1 (by rw [e1]; omega) (by omega)
      refine ⟨new', nodes', x', steps', cn', e2, t2, ?_, by rw [eH2, eH], by rw [sb2, sb],
        by rw [sn2, sn], ?_⟩
      · intro z
        rw [hm2 z, member_insert]
        simp only [List.mem_cons]
        constructor
        · rintro (h | h | h)
          · exact Or.inl (Or.inr h)
          · exact Or.inl (Or.inl h)
          · exact Or.inr h
        · rintro ((h | h) | h)
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
      · intro z hz hmz
        have hzx : z ≠ x.toNat := fun c => hz (by rw [c]; simp)
        have hzy : z ∉ ys := fun c => hz (by simp [c])
        have hm1 : ¬ Member (upd cn (ix new (Hs nodes x.toNat))
            (x.toNat :: cn (ix new (Hs nodes x.toNat)))) z := by
          intro c
          rcases (member_insert cn _ _ z).mp c with c | c
          · exact hzx c
          · exact hmz c
        obtain ⟨a1, a2⟩ := fr2 z hzy hm1
        exact ⟨a1.trans (fN z hzx), a2.trans (fP z hzx hmz)⟩

/-- The outer loop of `hash_rehash_step`. -/
theorem rehash_loop1 (budget n bound : UInt32) :
    ∀ (fuel : Nat) (old new : Array UInt32) (nodes : Array HashNode) (co cn : Nat → List Nat)
      (c moved : UInt32),
    Split old new nodes c.toNat co cn → n.toNat = old.size → bound.toNat = nodes.size →
    moved.toNat ≤ budget.toNat → n.toNat - c.toNat + nodes.size < fuel →
    ∃ old' new' nodes' c' moved' co' cn',
      hash_rehash_step.loop1 old new nodes budget n bound c moved fuel
        = some (old', new', nodes', c', moved') ∧
      Split old' new' nodes' c'.toNat co' cn' ∧ (∀ x, SMember co' cn' x ↔ SMember co cn x) ∧
      Hs nodes' = Hs nodes ∧ old'.size = old.size ∧ new'.size = new.size ∧
      nodes'.size = nodes.size ∧
      (c.toNat ≤ n.toNat → c'.toNat = min n.toNat (c.toNat + (budget.toNat - moved.toNat))) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ h; omega
  | succ fuel ih =>
    intro old new nodes co cn c moved s hn hbd hmv hf
    have z : (0 : UInt32).toNat = 0 := rfl
    rw [hash_rehash_step.loop1]
    by_cases hgo : c < n ∧ moved < budget
    · have k : ((decide (c < n)) && (decide (moved < budget))) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact hgo
      rw [if_pos k]
      dsimp only
      have hlt' : c.toNat < n.toNat := UInt32.lt_iff_toNat_lt.mp hgo.1
      have hmv' : moved.toNat < budget.toNat := UInt32.lt_iff_toNat_lt.mp hgo.2
      have hn32 := n.toNat_lt
      have hb32 := budget.toNat_lt
      have ec : (c + (1 : UInt32)).toNat = c.toNat + 1 := add1 _ (by omega)
      have em : (moved + (1 : UInt32)).toNat = moved.toNat + 1 := add1 _ (by omega)
      have hcs : c.toNat < old.size := by omega
      have hlen := s.told.length_le c.toNat
      obtain ⟨new1, nodes1, x1, st1, cn1, e, t1, hm1, eH, sb, sn, fr⟩ := rehash_loop2 bound
        (co c.toNat) new nodes cn (old.getD c.toNat (0 : UInt32)) (0 : UInt32) fuel s.tnew hbd
        (s.told.chain c.toNat hcs).next (s.told.nodup c.toNat).1
        (fun y hy hm => s.disjoint ⟨_, hy⟩ hm) (by rw [z]; omega) (by omega)
      simp only [e, bind, Option.bind]
      have s1 : Split (old.setIfInBounds c.toNat NIL) new1 nodes1 (c + (1 : UInt32)).toNat
          (upd co c.toNat []) cn1 := by
        refine ⟨⟨by rw [Array.size_setIfInBounds]; exact s.told.bpos,
          by rw [Array.size_setIfInBounds]; exact s.told.bsz, by rw [sn]; exact s.told.nsz,
          ?_, ?_, ?_⟩, t1, ?_, ?_⟩
        · intro b hb
          rw [Array.size_setIfInBounds] at hb
          rw [Bk_set hcs, sn]
          by_cases hbc : b = c.toNat
          · simp only [upd_apply, hbc, ↓reduceIte]
            show NIL.toNat = NILn
            rfl
          · simp only [upd_apply, hbc, ↓reduceIte]
            refine Chain.congr ?_ (s.told.chain b hb)
            intro y hy
            exact fr y (fun c2 => hbc (s.told.disjoint hy c2)) (fun c2 => s.disjoint ⟨b, hy⟩ c2)
        · intro b hb x hx
          rw [Array.size_setIfInBounds] at hb
          rw [eH, ix_set]
          by_cases hbc : b = c.toNat
          · simp only [upd_apply, hbc, ↓reduceIte] at hx
            cases hx
          · simp only [upd_apply, hbc, ↓reduceIte] at hx
            exact s.told.home b hb x hx
        · intro b hb
          rw [Array.size_setIfInBounds] at hb
          have : b ≠ c.toNat := by omega
          simp only [upd_apply, this, ↓reduceIte]
          exact s.told.out b hb
        · intro b hb
          rw [ec] at hb
          by_cases hbc : b = c.toNat
          · simp only [upd_apply, hbc, ↓reduceIte]
          · simp only [upd_apply, hbc, ↓reduceIte]
            exact s.moved b (by omega)
        · intro b x hx
          rw [eH, ix_set, ec]
          rcases (hm1 x).mp ⟨b, hx⟩ with h | h
          · have := (s.told.mem h).2.1
            omega
          · have := s.new_lt h
            omega
      obtain ⟨old2, new2, nodes2, c2, moved2, co2, cn2, e2, s2, hmem2, eH2, so2, sb2, sn2, hc2⟩ :=
        ih (old.setIfInBounds c.toNat NIL) new1 nodes1 (upd co c.toNat []) cn1 (c + (1 : UInt32))
          (moved + (1 : UInt32)) s1 (by rw [Array.size_setIfInBounds]; exact hn)
          (by rw [sn]; exact hbd) (by rw [em]; omega) (by rw [ec, sn]; omega)
      refine ⟨old2, new2, nodes2, c2, moved2, co2, cn2, e2, s2, ?_, by rw [eH2, eH],
        by rw [so2, Array.size_setIfInBounds], by rw [sb2, sb], by rw [sn2, sn], ?_⟩
      · intro x
        rw [hmem2 x]
        unfold SMember
        rw [hm1 x]
        constructor
        · rintro (⟨b, hb⟩ | h | h)
          · by_cases hbc : b = c.toNat
            · simp only [upd_apply, hbc, ↓reduceIte] at hb
              cases hb
            · simp only [upd_apply, hbc, ↓reduceIte] at hb
              exact Or.inl ⟨b, hb⟩
          · exact Or.inl ⟨c.toNat, h⟩
          · exact Or.inr h
        · rintro (⟨b, hb⟩ | h)
          · by_cases hbc : b = c.toNat
            · right; left
              rw [hbc] at hb
              exact hb
            · left
              exact ⟨b, by simp [hbc, hb]⟩
          · exact Or.inr (Or.inr h)
      · intro hcn
        have := hc2 (by rw [ec]; omega)
        rw [this, ec, em]
        omega
    · have k : ¬ ((decide (c < n)) && (decide (moved < budget))) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact hgo
      rw [if_neg k]
      refine ⟨old, new, nodes, c, moved, co, cn, rfl, s, fun _ => Iff.rfl, rfl, rfl, rfl, rfl, ?_⟩
      intro hcn
      have : ¬ (c.toNat < n.toNat ∧ moved.toNat < budget.toNat) := by
        rw [← UInt32.lt_iff_toNat_lt, ← UInt32.lt_iff_toNat_lt]
        exact hgo
      omega

/-- `hash_rehash_step` on a set in the middle of a rehash: the result is
again one, at the returned cursor, with the same members and the same
stored hashes. From a cursor within `old` the returned cursor is
`min old.size (cursor + budget)`. -/
theorem hash_rehash_step_spec {old new : Array UInt32} {nodes : Array HashNode}
    {co cn : Nat → List Nat} {cursor : UInt32} (s : Split old new nodes cursor.toNat co cn)
    (budget : UInt32) {fuel : Nat} (hf : old.size + nodes.size < fuel) :
    ∃ c' old' new' nodes' co' cn',
      hash_rehash_step old new nodes cursor budget fuel = some (c', old', new', nodes') ∧
      Split old' new' nodes' c'.toNat co' cn' ∧ (∀ x, SMember co' cn' x ↔ SMember co cn x) ∧
      Hs nodes' = Hs nodes ∧ old'.size = old.size ∧ new'.size = new.size ∧
      nodes'.size = nodes.size ∧
      (cursor.toNat ≤ old.size → c'.toNat = min old.size (cursor.toNat + budget.toNat)) := by
  have hsz := usz s.told.bsz
  have hbd := usz s.told.nsz
  have z : (0 : UInt32).toNat = 0 := rfl
  obtain ⟨old', new', nodes', c', moved', co', cn', e, s', hm, eH, so, sb, sn, hc⟩ :=
    rehash_loop1 budget old.size.toUInt32 nodes.size.toUInt32 fuel old new nodes co cn cursor
      (0 : UInt32) s hsz hbd (Nat.zero_le _) (by rw [hsz]; omega)
  unfold hash_rehash_step
  simp only [e, bind, Option.bind]
  refine ⟨c', old', new', nodes', co', cn', rfl, s', hm, eH, so, sb, sn, ?_⟩
  intro h
  have := hc (by rw [hsz]; exact h)
  rw [this, hsz, z]
  omega

/-- `hash_rehash_all` from a table on `old` and an empty table on `new`
(`hash_buckets_init`): `new` becomes a table with exactly the members of
`old`, the stored hashes are unchanged, and `old` is left empty. -/
theorem hash_rehash_all_spec {old new : Array UInt32} {nodes : Array HashNode}
    {co : Nat → List Nat} (t : Table old nodes co) (tn : Table new nodes (fun _ => []))
    {fuel : Nat} (hf : old.size + nodes.size < fuel) :
    ∃ old' new' nodes' cn', hash_rehash_all old new nodes fuel = some ((), old', new', nodes') ∧
      Table new' nodes' cn' ∧ (∀ x, Member cn' x ↔ Member co x) ∧ Hs nodes' = Hs nodes ∧
      Table old' nodes' (fun _ => []) ∧ old'.size = old.size ∧ new'.size = new.size ∧
      nodes'.size = nodes.size := by
  have z : (0 : UInt32).toNat = 0 := rfl
  have s0 : Split old new nodes (0 : UInt32).toNat co (fun _ => []) := Split.start t tn
  obtain ⟨c', old', new', nodes', co', cn', e, s', hm, eH, so, sb, sn, hc⟩ :=
    hash_rehash_step_spec s0 old.size.toUInt32 hf
  have hc' := hc (Nat.zero_le _)
  rw [usz t.bsz, z] at hc'
  have hall := s'.done (by rw [so, hc']; omega)
  have eco : co' = fun _ => [] := funext hall
  unfold hash_rehash_all
  simp only [e, bind, Option.bind]
  refine ⟨old', new', nodes', cn', rfl, s'.tnew, ?_, eH, by rw [← eco]; exact s'.told, so, sb, sn⟩
  intro x
  have h1 := hm x
  constructor
  · intro h
    rcases h1.mp (Or.inr h) with h2 | ⟨b, h2⟩
    · exact h2
    · cases h2
  · intro h
    rcases h1.mpr (Or.inl h) with ⟨b, h2⟩ | h2
    · rw [hall b] at h2
      cases h2
    · exact h2

/-! ## Safe mode during a rehash

Evaluated by the kernel on the extraction. -/

/-- Hooks 0 (hash 0) and 1 (hash 2) in bucket 0 of a two-bucket `old`. -/
def movedNodes : Array HashNode := #[⟨0, 1, NIL⟩, ⟨2, NIL, 0⟩]

/-- After one step of a rehash into a one-bucket `new`, both hooks are in
`new`. `hash_try_erase` given `old` for hook 1 returns `Err NotLinked` and
changes neither `old` nor the hooks; `new` still passes `hash_validate`
and `hash_split_find` finds hash 2 at hook 1. Given `new`, it returns
`Ok 1`. (Before the membership walk `hash_holds` was added the first call
returned `Ok 1` and `new` no longer passed `hash_validate`.) -/
theorem try_erase_wrong_array_refused :
    ((hash_rehash_step #[0, NIL] #[NIL] movedNodes 0 1 40).bind fun s =>
      (hash_try_erase s.2.1 s.2.2.2 1 40).bind fun r =>
        (hash_split_find r.2.1 s.2.2.1 r.2.2 s.1 2 40).bind fun f =>
          (hash_validate s.2.2.1 r.2.2 40).bind fun v =>
            (hash_try_erase s.2.2.1 s.2.2.2 1 40).map fun r2 =>
              (s.1, r.1, decide (r.2.1 = s.2.1 ∧ r.2.2 = s.2.2.2), f.1, v.1, r2.1))
      = some (1, .Err .NotLinked, true, 1, true, .Ok 1) := by decide

/-- `hash_rehash_all` into an empty `new` (the nonempty bucket array that
`Table` asks for is not checked): in the extraction, where a read out of
range gives 0 and a store out of range is dropped, hook 0 ends up linked to
itself, `old` is emptied and `new` holds nothing. -/
theorem rehash_into_empty_loses :
    hash_rehash_all #[0] #[] #[⟨0, NIL, NIL⟩] 40 = some ((), #[NIL], #[], #[⟨0, 0, 0⟩]) := by
  decide

end Oak.Stdlib.Intrusive.HashSet

