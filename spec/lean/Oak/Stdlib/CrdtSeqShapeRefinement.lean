import Oak.Stdlib.CrdtSeqInsertRefinement

/-!
# Oak.Stdlib.CrdtSeqShapeRefinement — what tree shape gives the sequence's order

Model only (`stdlib/crdt_seq.oak` is not mentioned): the facts about the
document order `order` that follow from the state invariant `SeqValid`
alone, and the two clauses of the index invariants that were carried as
hypotheses and are consequences of them.

* `UpChain nodes (a :: P)`: `P` is the list of the ids of the ancestors of
  the node with id `a`, nearest first, ending at a child of the root.
  A node has at most one chain (`chain_unique`), a chain has no duplicates
  (`chain_nodup`) and so at most `len(nodes)` ids (`chain_length`).
  `Rooted nodes`: every node has a chain. This is "the nodes are a tree
  under the root", stated without the traversal.
* **`order_deep`**: on a valid state the traversal is complete at depth
  `len(nodes)`: walking deeper adds nothing. This is the `deep` clause of
  `Depths`, which therefore follows from its `cols` clause
  (`Depths.of_cols`). It holds for every valid state, a tree or not: the
  nodes the traversal reaches from the root always form a tree, because a
  node has one parent.
* **`order_nodup`**: on a valid state no node occurs twice in the order,
  and every node of the order is a node of the array (`order_sub`), so the
  order has at most `len(nodes)` nodes (`order_length_le`).
* **`rooted_iff`**: on a valid state, `Rooted nodes` exactly when the order
  holds `len(nodes)` nodes (the `rooted` clause of `IndexReads`), and then
  it holds every node (`order_covers`).
* **`once_of_reads`**: on a valid state `IndexReads` gives the `once`
  clause of `Indexed`: each array position is named by exactly one order
  slot. So `Indexed` is `IndexReads` and the block counts
  (`Indexed.of_reads`).
-/

set_option autoImplicit false

namespace Oak.Stdlib.Crdt.SeqRefinement

/-! ## Lists of nodes -/

theorem mem_toList (nodes : Array SeqNode) (c : SeqNode) :
    c ∈ nodes.toList ↔ ∃ j, j < nodes.size ∧ nodes.getD j default = c := by
  rw [List.mem_iff_getElem?]
  constructor
  · rintro ⟨j, hj⟩
    have hlt : j < nodes.size := by
      apply Classical.byContradiction
      intro hge
      rw [List.getElem?_eq_none (by rw [Array.length_toList]; omega)] at hj
      exact absurd hj (by simp)
    rw [toList_getD nodes j hlt] at hj
    exact ⟨j, hlt, Option.some.inj hj⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, toList_getD nodes j hj⟩

theorem mem_children (nodes : Array SeqNode) (pid : UInt64) (s : Bool) (c : SeqNode) :
    c ∈ children nodes pid s ↔ c ∈ nodes.toList ∧ c.parent = pid ∧ isRight c = s := by
  unfold children
  rw [List.mem_filter, Bool.and_eq_true, beq_iff_eq, beq_iff_eq]

/-- Two nodes of a sorted array with one id are one node. -/
theorem toList_id_inj {nodes : Array SeqNode} (hs : IdSorted nodes) (a b : SeqNode)
    (ha : a ∈ nodes.toList) (hb : b ∈ nodes.toList) (h : a.id_ = b.id_) : a = b := by
  obtain ⟨i, hi, rfl⟩ := (mem_toList nodes a).mp ha
  obtain ⟨j, hj, rfl⟩ := (mem_toList nodes b).mp hb
  rw [hs.inj i j hi hj h]

theorem toList_pairwise {nodes : Array SeqNode} (hs : IdSorted nodes) :
    nodes.toList.Pairwise (fun a b => a.id_ ≠ b.id_) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  rw [Array.length_toList] at hi hj
  have h1 := toList_getD nodes i hi
  have h2 := toList_getD nodes j hj
  rw [List.getElem?_eq_getElem (by rw [Array.length_toList]; exact hi)] at h1
  rw [List.getElem?_eq_getElem (by rw [Array.length_toList]; exact hj)] at h2
  rw [Option.some.inj h1, Option.some.inj h2]
  intro he
  have := hs.lt i j hij hj
  unfold idAt at this
  rw [he] at this
  exact UInt64.lt_irrefl _ this

theorem toList_nodup {nodes : Array SeqNode} (hs : IdSorted nodes) : nodes.toList.Nodup :=
  (toList_pairwise hs).imp (fun h he => h (by rw [he]))

/-- A list that covers no more than a duplicate-free sublist of it has the
same elements. -/
theorem subset_of_nodup_length {α : Type} : ∀ (l m : List α), l.Nodup → l ⊆ m →
    m.length ≤ l.length → m ⊆ l := by
  classical
  intro l
  induction l with
  | nil =>
    intro m _ _ hlen x hx
    have : m = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    rw [this] at hx
    exact hx
  | cons a t ih =>
    intro m hnd hsub hlen x hx
    rw [List.nodup_cons] at hnd
    have ha : a ∈ m := hsub List.mem_cons_self
    have htsub : t ⊆ m.erase a := by
      intro y hy
      have hya : y ≠ a := fun h => hnd.1 (h ▸ hy)
      exact (List.mem_erase_of_ne hya).2 (hsub (List.mem_cons_of_mem _ hy))
    have hl : (m.erase a).length = m.length - 1 := by rw [List.length_erase]; simp [ha]
    have hlm : 0 < m.length := List.length_pos_of_mem ha
    have := ih (m.erase a) hnd.2 htsub (by rw [hl]; simp at hlen; omega)
    by_cases hxa : x = a
    · rw [hxa]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (this ((List.mem_erase_of_ne hxa).2 hx))

/-! ## Parent chains -/

/-- `UpChain nodes (a :: P)`: the node with id `a` is held, and `P` lists
the ids of its ancestors, nearest first, up to a child of the root. -/
def UpChain (nodes : Array SeqNode) : List UInt64 → Prop
  | [] => True
  | a :: rest => ∃ j, j < nodes.size ∧ idAt nodes j = a ∧
      (nodes.getD j default).parent = rest.headD 0 ∧ UpChain nodes rest

/-- **The nodes are a tree under the root**: every node has a chain of
parents that ends at a child of the root. -/
def Rooted (nodes : Array SeqNode) : Prop :=
  ∀ j, j < nodes.size → ∃ P, UpChain nodes (idAt nodes j :: P)

theorem chain_ne_zero {nodes : Array SeqNode} {vv : Array UInt64} (hv : SeqValid nodes vv)
    (a : UInt64) (P : List UInt64) (h : UpChain nodes (a :: P)) : a ≠ 0 := by
  obtain ⟨j, hj, hid, _, _⟩ := h
  rw [← hid]
  exact nodeOk_id_ne _ (hv.node j hj)

/-- A node has one chain. -/
theorem chain_unique {nodes : Array SeqNode} {vv : Array UInt64} (hv : SeqValid nodes vv) :
    ∀ (P Q : List UInt64) (a : UInt64), UpChain nodes (a :: P) → UpChain nodes (a :: Q) → P = Q := by
  intro P
  induction P with
  | nil =>
    intro Q a hP hQ
    obtain ⟨j, hj, hid, hpar, _⟩ := hP
    obtain ⟨j', hj', hid', hpar', hrest⟩ := hQ
    have hjj : j = j' := hv.sorted.inj j j' hj hj' (by rw [hid, hid'])
    subst hjj
    cases Q with
    | nil => rfl
    | cons b Q =>
      exfalso
      apply chain_ne_zero hv b Q hrest
      rw [hpar] at hpar'
      exact hpar'.symm
  | cons b P ih =>
    intro Q a hP hQ
    obtain ⟨j, hj, hid, hpar, hrestP⟩ := hP
    obtain ⟨j', hj', hid', hpar', hrest⟩ := hQ
    have hjj : j = j' := hv.sorted.inj j j' hj hj' (by rw [hid, hid'])
    subst hjj
    cases Q with
    | nil =>
      exfalso
      apply chain_ne_zero hv b P hrestP
      rw [hpar'] at hpar
      exact hpar.symm
    | cons b' Q =>
      have hb : b = b' := by
        rw [hpar] at hpar'
        exact hpar'
      subst hb
      rw [ih Q b hrestP hrest]

theorem chain_suffix (nodes : Array SeqNode) : ∀ (L : List UInt64) (a : UInt64), UpChain nodes L →
    a ∈ L → ∃ Q, UpChain nodes (a :: Q) ∧ Q.length < L.length := by
  intro L
  induction L with
  | nil => intro a _ h; exact absurd h List.not_mem_nil
  | cons b L ih =>
    intro a hL ha
    rcases List.mem_cons.mp ha with rfl | hin
    · exact ⟨L, hL, by simp⟩
    · obtain ⟨_, _, _, _, hrest⟩ := hL
      obtain ⟨Q, hQ, hlen⟩ := ih a hrest hin
      exact ⟨Q, hQ, by rw [List.length_cons]; omega⟩

/-- A chain has no duplicates: a node is not its own ancestor. -/
theorem chain_nodup {nodes : Array SeqNode} {vv : Array UInt64} (hv : SeqValid nodes vv) :
    ∀ (L : List UInt64), UpChain nodes L → L.Nodup := by
  intro L
  induction L with
  | nil => intro _; exact List.nodup_nil
  | cons a L ih =>
    intro hL
    rw [List.nodup_cons]
    have hrest : UpChain nodes L := by
      obtain ⟨_, _, _, _, h⟩ := hL
      exact h
    refine ⟨fun hin => ?_, ih hrest⟩
    obtain ⟨Q, hQ, hlen⟩ := chain_suffix nodes L a hrest hin
    have := chain_unique hv L Q a hL hQ
    rw [this] at hlen
    omega

/-- A chain has at most as many ids as the array has nodes. -/
theorem chain_length {nodes : Array SeqNode} {vv : Array UInt64} (hv : SeqValid nodes vv)
    (L : List UInt64) (h : UpChain nodes L) : L.length ≤ nodes.size := by
  have hsub : L ⊆ nodes.toList.map (·.id_) := by
    intro a ha
    obtain ⟨Q, hQ, _⟩ := chain_suffix nodes L a h ha
    obtain ⟨j, hj, hid, _, _⟩ := hQ
    rw [List.mem_map]
    exact ⟨nodes.getD j default, (mem_toList nodes _).mpr ⟨j, hj, rfl⟩, hid⟩
  have := (chain_nodup hv L h).length_le_of_subset hsub
  rw [List.length_map, Array.length_toList] at this
  exact this

/-- A child of a node with a chain has the chain one longer. -/
theorem chain_child (nodes : Array SeqNode) (c : SeqNode) (T : List UInt64)
    (hc : c ∈ nodes.toList) (hp : c.parent = T.headD 0) (hT : UpChain nodes T) :
    UpChain nodes (c.id_ :: T) := by
  obtain ⟨j, hj, rfl⟩ := (mem_toList nodes c).mp hc
  exact ⟨j, hj, rfl, hp, hT⟩

/-! ## The traversal is complete at depth `len(nodes)` -/

/-- The subtree of the node with this id has fewer than `f` levels below
the node's own. -/
def Fits (ch : UInt64 → Bool → List SeqNode) : Nat → UInt64 → Prop
  | 0, _ => False
  | f + 1, id => ∀ s c, c ∈ ch id s → Fits ch f c.id_

theorem fits_of_chain {nodes : Array SeqNode} {vv : Array UInt64} (hv : SeqValid nodes vv) :
    ∀ (f : Nat) (a : UInt64) (P : List UInt64), UpChain nodes (a :: P) →
      nodes.size ≤ P.length + f → Fits (children nodes) f a := by
  intro f
  induction f with
  | zero =>
    intro a P h hlen
    have := chain_length hv _ h
    rw [List.length_cons] at this
    omega
  | succ f ih =>
    intro a P h hlen s c hc
    rw [mem_children] at hc
    apply ih c.id_ (a :: P) (chain_child nodes c (a :: P) hc.1 hc.2.1 h)
    rw [List.length_cons]
    omega

/-- A walk whose subtree fits its depth is the same at every greater depth. -/
theorem walkC_stable (ch : UInt64 → Bool → List SeqNode) : ∀ (f : Nat) (c : SeqNode),
    Fits ch f c.id_ → ∀ g, f ≤ g → ∀ r l, walkC ch g c r l = walkC ch f c r l := by
  intro f
  induction f with
  | zero => intro c h; exact absurd h (fun h => h)
  | succ f ih =>
    intro c h g hg r l
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    rw [walkC_succ, walkC_succ]
    rw [flatMap_ext_mem (ch c.id_ false) (fun a ha => ih a (h false a ha) g (by omega) _ _),
      flatMap_ext_mem (ch c.id_ true) (fun a ha => ih a (h true a ha) g (by omega) _ _)]

theorem root_child_chain (nodes : Array SeqNode) (c : SeqNode) (hc : c ∈ children nodes 0 true) :
    c ∈ nodes.toList ∧ UpChain nodes [c.id_] := by
  rw [mem_children] at hc
  exact ⟨hc.1, chain_child nodes c [] hc.1 hc.2.1 trivial⟩

/-- **The `deep` clause of `Depths` holds on every valid state**: the
annotated order at any depth of at least `len(nodes)` is the one at
`len(nodes)`. -/
theorem order_deep {nodes : Array SeqNode} {vv : Array UInt64} (hv : SeqValid nodes vv) (f : Nat)
    (hf : nodes.size ≤ f) : orderC (children nodes) f = orderC (children nodes) nodes.size := by
  unfold orderC
  apply flatMap_ext_mem
  intro c hc
  exact walkC_stable _ nodes.size c
    (fits_of_chain hv nodes.size c.id_ [] (root_child_chain nodes c hc).2 (by simp)) f hf 1 0

/-- The depth columns alone give `Depths` on a valid state. -/
theorem Depths.of_cols {nodes : Array SeqNode} {vv : Array UInt64} {index : Array UInt32}
    (hv : SeqValid nodes vv)
    (hcols : ∀ q, q < nodes.size → ∃ e, (orderC (children nodes) nodes.size)[q]? = some e ∧
      (rWord index q).toNat = e.2.1 ∧ (lWord index q).toNat = e.2.2) : Depths nodes index :=
  ⟨hcols, order_deep hv⟩

/-! ## The traversal has no duplicates -/

/-- Two entries name different nodes. -/
abbrev IdNe (a b : Entry) : Prop := a.1.id_ ≠ b.1.id_

/-- Every entry of the walk of a node is a node of the array whose chain
ends with the node's. -/
theorem walkC_chain (nodes : Array SeqNode) : ∀ (f : Nat) (c : SeqNode) (r l : Nat)
    (P : List UInt64) (e : Entry), c ∈ nodes.toList → UpChain nodes (c.id_ :: P) →
    e ∈ walkC (children nodes) f c r l →
    e.1 ∈ nodes.toList ∧
      ∃ K K', UpChain nodes (e.1.id_ :: K) ∧ e.1.id_ :: K = K' ++ c.id_ :: P := by
  intro f
  induction f with
  | zero => intro c r l P e _ _ h; exact absurd h List.not_mem_nil
  | succ f ih =>
    intro c r l P e hc hP h
    rw [walkC_succ, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_flatMap] at h
    have sub : ∀ (s : Bool) (a : SeqNode) (r' l' : Nat), a ∈ children nodes c.id_ s →
        e ∈ walkC (children nodes) f a r' l' →
        e.1 ∈ nodes.toList ∧
          ∃ K K', UpChain nodes (e.1.id_ :: K) ∧ e.1.id_ :: K = K' ++ c.id_ :: P := by
      intro s a r' l' ha he
      rw [mem_children] at ha
      obtain ⟨hin, K, K', hK, heq⟩ := ih a r' l' (c.id_ :: P) e ha.1
        (chain_child nodes a (c.id_ :: P) ha.1 ha.2.1 hP) he
      exact ⟨hin, K, K' ++ [a.id_], hK, by rw [heq]; simp⟩
    rcases h with ⟨a, ha, he⟩ | rfl | ⟨a, ha, he⟩
    · exact sub false a _ _ ha he
    · exact ⟨hc, P, [], hP, rfl⟩
    · exact sub true a _ _ ha he

/-- The walks of two siblings share no node, and no walk of a child holds
the parent. -/
theorem walkC_apart {nodes : Array SeqNode} {vv : Array UInt64} (hv : SeqValid nodes vv)
    (f : Nat) (T : List UInt64) (a b : SeqNode) (ra la rb lb : Nat)
    (ha : a ∈ nodes.toList) (hb : b ∈ nodes.toList) (hab : a.id_ ≠ b.id_)
    (hTa : UpChain nodes (a.id_ :: T)) (hTb : UpChain nodes (b.id_ :: T)) (x y : Entry)
    (hx : x ∈ walkC (children nodes) f a ra la) (hy : y ∈ walkC (children nodes) f b rb lb) :
    IdNe x y := by
  intro he
  obtain ⟨_, K, K', hK, heq⟩ := walkC_chain nodes f a ra la T x ha hTa hx
  obtain ⟨_, L, L', hL, heq'⟩ := walkC_chain nodes f b rb lb T y hb hTb hy
  rw [he] at hK heq
  have hKL := chain_unique hv K L _ hK hL
  rw [hKL, heq'] at heq
  have := (List.append_inj' heq (by simp)).2
  exact hab (List.cons.inj this).1.symm

theorem walkC_not_parent {nodes : Array SeqNode} {vv : Array UInt64} (hv : SeqValid nodes vv)
    (f : Nat) (P : List UInt64) (c a : SeqNode) (ra la : Nat) (s : Bool)
    (hP : UpChain nodes (c.id_ :: P)) (ha : a ∈ children nodes c.id_ s) (y : Entry)
    (hy : y ∈ walkC (children nodes) f a ra la) : y.1.id_ ≠ c.id_ := by
  intro he
  rw [mem_children] at ha
  obtain ⟨_, K, K', hK, heq⟩ := walkC_chain nodes f a ra la (c.id_ :: P) y ha.1
    (chain_child nodes a (c.id_ :: P) ha.1 ha.2.1 hP) hy
  rw [he] at hK
  have hKP := chain_unique hv K P _ hK hP
  have hlen := congrArg List.length heq
  rw [hKP] at hlen
  simp at hlen
  omega

/-- The walks of a list of siblings share no node when each walk has no
duplicates. -/
theorem flat_pairwise {nodes : Array SeqNode} {vv : Array UInt64} (hv : SeqValid nodes vv)
    (f : Nat) (T : List UInt64) (pid : UInt64) (s : Bool) (r l : Nat)
    (hpid : ∀ a, a ∈ children nodes pid s → UpChain nodes (a.id_ :: T))
    (hone : ∀ a, a ∈ children nodes pid s → (walkC (children nodes) f a r l).Pairwise IdNe) :
    ((children nodes pid s).flatMap (fun a => walkC (children nodes) f a r l)).Pairwise IdNe := by
  rw [List.pairwise_flatMap]
  refine ⟨hone, ?_⟩
  have hp : (children nodes pid s).Pairwise (fun a b => a.id_ ≠ b.id_) :=
    (toList_pairwise hv.sorted).filter _
  refine hp.imp_of_mem ?_
  intro a b ha hb hab x hx y hy
  exact walkC_apart hv f T a b r l r l ((mem_children nodes pid s a).mp ha).1
    ((mem_children nodes pid s b).mp hb).1 hab (hpid a ha) (hpid b hb) x y hx hy

/-- The walk of a node with a chain has no duplicates. -/
theorem walkC_pairwise {nodes : Array SeqNode} {vv : Array UInt64} (hv : SeqValid nodes vv) :
    ∀ (f : Nat) (c : SeqNode) (r l : Nat) (P : List UInt64), c ∈ nodes.toList →
      UpChain nodes (c.id_ :: P) → (walkC (children nodes) f c r l).Pairwise IdNe := by
  intro f
  induction f with
  | zero => intro c r l P _ _; exact List.Pairwise.nil
  | succ f ih =>
    intro c r l P hc hP
    have hkid : ∀ s a, a ∈ children nodes c.id_ s →
        a ∈ nodes.toList ∧ UpChain nodes (a.id_ :: c.id_ :: P) := by
      intro s a ha
      have ha' := (mem_children nodes c.id_ s a).mp ha
      exact ⟨ha'.1, chain_child nodes a (c.id_ :: P) ha'.1 ha'.2.1 hP⟩
    have hside : ∀ s r' l', ((children nodes c.id_ s).flatMap
        (fun a => walkC (children nodes) f a r' l')).Pairwise IdNe := fun s r' l' =>
      flat_pairwise hv f (c.id_ :: P) c.id_ s r' l' (fun a ha => (hkid s a ha).2)
        (fun a ha => ih a r' l' (c.id_ :: P) (hkid s a ha).1 (hkid s a ha).2)
    rw [walkC_succ, List.pairwise_append]
    refine ⟨hside false _ _, ?_, ?_⟩
    · rw [List.pairwise_cons]
      refine ⟨?_, hside true _ _⟩
      intro y hy
      rw [List.mem_flatMap] at hy
      obtain ⟨a, ha, hy⟩ := hy
      exact fun he => walkC_not_parent hv f P c a _ _ true hP ha y hy he.symm
    · intro x hx y hy
      rw [List.mem_flatMap] at hx
      obtain ⟨a, ha, hx⟩ := hx
      rcases List.mem_cons.mp hy with rfl | hy
      · exact walkC_not_parent hv f P c a _ _ false hP ha x hx
      · rw [List.mem_flatMap] at hy
        obtain ⟨b, hb, hy⟩ := hy
        have ha' := (mem_children nodes c.id_ false a).mp ha
        have hb' := (mem_children nodes c.id_ true b).mp hb
        refine walkC_apart hv f (c.id_ :: P) a b _ _ _ _ ha'.1 hb'.1 ?_ (hkid false a ha).2
          (hkid true b hb).2 x y hx hy
        intro he
        have := toList_id_inj hv.sorted a b ha'.1 hb'.1 he
        rw [this, hb'.2.2] at ha'
        exact absurd ha'.2.2 (by decide)

/-- The annotated order of a valid state has no duplicates, at any depth. -/
theorem orderC_pairwise {nodes : Array SeqNode} {vv : Array UInt64} (hv : SeqValid nodes vv)
    (f : Nat) : (orderC (children nodes) f).Pairwise IdNe := by
  unfold orderC
  exact flat_pairwise hv f [] 0 true 1 0 (fun a ha => (root_child_chain nodes a ha).2)
    (fun a ha => walkC_pairwise hv f a 1 0 [] (root_child_chain nodes a ha).1
      (root_child_chain nodes a ha).2)

/-- **No node occurs twice in the document order of a valid state.** -/
theorem order_nodup {nodes : Array SeqNode} {vv : Array UInt64} (hv : SeqValid nodes vv) :
    (order nodes).Nodup := by
  rw [← orderC_fst nodes]
  exact (orderC_pairwise hv nodes.size).map _ (fun a b h he => h (by rw [he]))

/-- Every entry of the annotated order is a node of the array and has a
chain. -/
theorem orderC_chain (nodes : Array SeqNode) (f : Nat) (e : Entry)
    (he : e ∈ orderC (children nodes) f) :
    e.1 ∈ nodes.toList ∧ ∃ K, UpChain nodes (e.1.id_ :: K) := by
  unfold orderC at he
  rw [List.mem_flatMap] at he
  obtain ⟨c, hc, he⟩ := he
  obtain ⟨hin, K, _, hK, _⟩ := walkC_chain nodes f c 1 0 [] e (root_child_chain nodes c hc).1
    (root_child_chain nodes c hc).2 he
  exact ⟨hin, K, hK⟩

/-- Every node of the order is a node of the array. -/
theorem order_sub (nodes : Array SeqNode) : order nodes ⊆ nodes.toList := by
  intro c hc
  rw [← orderC_fst nodes, List.mem_map] at hc
  obtain ⟨e, he, rfl⟩ := hc
  exact (orderC_chain nodes _ e he).1

/-- The order of a valid state has at most `len(nodes)` nodes. -/
theorem order_length_le {nodes : Array SeqNode} {vv : Array UInt64} (hv : SeqValid nodes vv) :
    (order nodes).length ≤ nodes.size := by
  have := (order_nodup hv).length_le_of_subset (order_sub nodes)
  rw [Array.length_toList] at this
  exact this

/-- When the order has `len(nodes)` nodes it holds every node. -/
theorem order_covers {nodes : Array SeqNode} {vv : Array UInt64} (hv : SeqValid nodes vv)
    (h : (order nodes).length = nodes.size) : nodes.toList ⊆ order nodes :=
  subset_of_nodup_length (order nodes) nodes.toList (order_nodup hv) (order_sub nodes)
    (by rw [Array.length_toList, h]; exact Nat.le_refl _)

/-! ## Tree shape and the length of the order -/

/-- A child of a node of a walk is a node of the walk one level deeper. -/
theorem walkC_child (ch : UInt64 → Bool → List SeqNode) : ∀ (f : Nat) (c : SeqNode) (r l : Nat)
    (e : Entry) (y : SeqNode) (s : Bool), e ∈ walkC ch f c r l → y ∈ ch e.1.id_ s →
    ∃ e', e' ∈ walkC ch (f + 1) c r l ∧ e'.1 = y := by
  intro f
  induction f with
  | zero => intro c r l e y s h; exact absurd h List.not_mem_nil
  | succ f ih =>
    intro c r l e y s h hy
    rw [walkC_succ, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_flatMap] at h
    rw [walkC_succ]
    rcases h with ⟨a, ha, he⟩ | rfl | ⟨a, ha, he⟩
    · obtain ⟨e', he', hy'⟩ := ih a _ _ e y s he hy
      exact ⟨e', List.mem_append_left _ (List.mem_flatMap.mpr ⟨a, ha, he'⟩), hy'⟩
    · have hself : ∀ r' l', (y, r', l') ∈ walkC ch (f + 1) y r' l' := by
        intro r' l'
        rw [walkC_succ]
        exact List.mem_append_right _ List.mem_cons_self
      cases s with
      | false =>
        exact ⟨_, List.mem_append_left _ (List.mem_flatMap.mpr ⟨y, hy, hself _ _⟩), rfl⟩
      | true =>
        exact ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _
          (List.mem_flatMap.mpr ⟨y, hy, hself _ _⟩)), rfl⟩
    · obtain ⟨e', he', hy'⟩ := ih a _ _ e y s he hy
      exact ⟨e', List.mem_append_right _ (List.mem_cons_of_mem _
        (List.mem_flatMap.mpr ⟨a, ha, he'⟩)), hy'⟩

/-- A node with a chain of `m` ancestors is in the annotated order at every
depth above `m`. -/
theorem chain_mem {nodes : Array SeqNode} {vv : Array UInt64} (hv : SeqValid nodes vv) :
    ∀ (P : List UInt64) (j : Nat), j < nodes.size → UpChain nodes (idAt nodes j :: P) →
      ∀ f, P.length + 1 ≤ f →
      ∃ e, e ∈ orderC (children nodes) f ∧ e.1 = nodes.getD j default := by
  intro P
  induction P with
  | nil =>
    intro j hj hP f hf
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    obtain ⟨j', hj', hid, hpar, _⟩ := hP
    have hjj := hv.sorted.inj j' j hj' hj hid
    subst hjj
    have hright : isRight (nodes.getD j' default) = true := by
      cases hr : isRight (nodes.getD j' default) with
      | true => rfl
      | false => exact absurd hpar ((hv.node j' hj).left_shape hr).1
    refine ⟨(nodes.getD j' default, 1, 0), ?_, rfl⟩
    unfold orderC
    rw [List.mem_flatMap]
    refine ⟨nodes.getD j' default, ?_, ?_⟩
    · rw [mem_children]
      exact ⟨(mem_toList nodes _).mpr ⟨j', hj, rfl⟩, hpar, hright⟩
    · rw [walkC_succ]
      exact List.mem_append_right _ List.mem_cons_self
  | cons b P ih =>
    intro j hj hP f hf
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    obtain ⟨j', hj', hid, hpar, hrest⟩ := hP
    have hjj := hv.sorted.inj j' j hj' hj hid
    subst hjj
    have hrest' := hrest
    obtain ⟨i, hi, hidb, _, _⟩ := hrest'
    rw [← hidb] at hrest
    obtain ⟨e, he, he1⟩ := ih i hi hrest f (by rw [List.length_cons] at hf; omega)
    unfold orderC at he ⊢
    rw [List.mem_flatMap] at he
    obtain ⟨c, hc, he⟩ := he
    obtain ⟨e', he', hy⟩ := walkC_child (children nodes) f c 1 0 e (nodes.getD j' default)
      (isRight (nodes.getD j' default)) he (by
        rw [mem_children, he1]
        exact ⟨(mem_toList nodes _).mpr ⟨j', hj, rfl⟩, by rw [hpar]; exact hidb.symm, rfl⟩)
    exact ⟨e', List.mem_flatMap.mpr ⟨c, hc, he'⟩, hy⟩

/-- **Tree shape is the `rooted` clause of `IndexReads`**: on a valid
state every node has a chain of parents to the root exactly when the
document order holds `len(nodes)` nodes. -/
theorem rooted_iff {nodes : Array SeqNode} {vv : Array UInt64} (hv : SeqValid nodes vv) :
    Rooted nodes ↔ (order nodes).length = nodes.size := by
  constructor
  · intro hr
    apply Nat.le_antisymm (order_length_le hv)
    have hsub : nodes.toList ⊆ order nodes := by
      intro c hc
      obtain ⟨j, hj, rfl⟩ := (mem_toList nodes c).mp hc
      obtain ⟨P, hP⟩ := hr j hj
      have hlen := chain_length hv _ hP
      rw [List.length_cons] at hlen
      obtain ⟨e, he, he1⟩ := chain_mem hv P j hj hP nodes.size hlen
      rw [← orderC_fst nodes, List.mem_map]
      exact ⟨e, he, he1⟩
    have := (toList_nodup hv.sorted).length_le_of_subset hsub
    rw [Array.length_toList] at this
    exact this
  · intro hlen j hj
    have hin := order_covers hv hlen ((mem_toList nodes _).mpr ⟨j, hj, rfl⟩)
    rw [← orderC_fst nodes, List.mem_map] at hin
    obtain ⟨e, he, he1⟩ := hin
    obtain ⟨_, K, hK⟩ := orderC_chain nodes _ e he
    rw [he1] at hK
    exact ⟨K, hK⟩

/-! ## Each node is named by one slot -/

/-- **The `once` clause of `Indexed` follows from `IndexReads` on a valid
state**: every array position is named by exactly one order slot. -/
theorem once_of_reads {nodes : Array SeqNode} {vv : Array UInt64} {index : Array UInt32}
    (hv : SeqValid nodes vv) (hx : IndexReads nodes index) (a : Nat) (ha : a < nodes.size) :
    ∃ q, q < nodes.size ∧ slotAt (slotWord index q) = a ∧
      ∀ q', q' < nodes.size → slotAt (slotWord index q') = a → q' = q := by
  have hin := order_covers hv hx.rooted ((mem_toList nodes _).mpr ⟨a, ha, rfl⟩)
  rw [List.mem_iff_getElem?] at hin
  obtain ⟨q, hq⟩ := hin
  have hqn : q < nodes.size := by
    apply Classical.byContradiction
    intro hge
    rw [List.getElem?_eq_none (by rw [hx.rooted]; omega)] at hq
    exact absurd hq (by simp)
  have hsq := hx.slot q hqn
  have hqa : slotAt (slotWord index q) = a := by
    rw [hsq.2.1] at hq
    exact hv.sorted.inj _ _ hsq.1 ha (congrArg (·.id_) (Option.some.inj hq))
  refine ⟨q, hqn, hqa, ?_⟩
  intro q' hq' hqa'
  have hsq' := hx.slot q' hq'
  rw [hqa'] at hsq'
  rw [hqa] at hsq
  exact (List.getElem?_inj (by rw [hx.rooted]; exact hq') (order_nodup hv)).mp
    (by rw [hsq'.2.1, hsq.2.1])

/-- `Indexed` is `IndexReads` and the block counts, on a valid state. -/
theorem Indexed.of_reads {nodes : Array SeqNode} {vv : Array UInt64} {index : Array UInt32}
    (hv : SeqValid nodes vv) (hx : IndexReads nodes index)
    (hb : ∀ b, b * 256 < nodes.size → (index.getD (2 + 3 * cap index + b) 0).toNat =
      liveUpTo index (min nodes.size (b * 256 + 256)) - liveUpTo index (b * 256)) :
    Indexed nodes index :=
  { toIndexReads := hx, once := once_of_reads hv hx, blocks := hb }

end Oak.Stdlib.Crdt.SeqRefinement
