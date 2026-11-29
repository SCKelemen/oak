import Oak.SATWatchRelocation

/-! Reachability of watch nodes after the extracted solver moves a watch.
Headers and next-node pointers occupy disjoint regions in the production arena. -/

namespace Oak.SATPropagation.WatchSearch.Relocation

inductive Pointer where
  | head (lit : UInt32)
  | link (node : UInt32)
  deriving DecidableEq

def Pointer.addr (l : SatLayout) : Pointer → Nat
  | .head lit => l.watch_head_at.toNat + lit.toNat
  | .link node => l.watch_next_at.toNat + node.toNat

def Pointer.valid (l : SatLayout) : Pointer → Prop
  | .head lit => lit.toNat < 2 * (l.vars.toNat + 1)
  | .link node => node.toNat < 2 * l.clause_cap.toNat

def Pointer.read (p : Pointer) (l : SatLayout) (m : Array UInt32) := m.getD (p.addr l) 0

def predecessor (f prev : UInt32) : Pointer := if prev = SAT_NONE then .head f else .link prev

private theorem addr_inj {l m} (regions : Regions l m) {a b : Pointer}
    (ha : a.valid l) (hb : b.valid l) : a.addr l = b.addr l ↔ a = b := by
  have := regions.heads
  cases a <;> cases b <;> simp_all [Pointer.valid, Pointer.addr, UInt32.toNat_inj] <;> omega

private theorem read_set (m : Array UInt32) (i q : Nat) (v : UInt32) (fits : i < m.size) :
    (m.setIfInBounds i v).getD q 0 = if q = i then v else m.getD q 0 := by
  by_cases h : q = i
  · subst q; simp [fits, Array.getD_eq_getD_getElem?]
  · simp [h, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_ne (Ne.symm h)]

private theorem add_addr (a b : UInt32) (room : a.toNat + b.toNat < 2^32) :
    (a+b).toNat = a.toNat + b.toNat := by rw [UInt32.toNat_add, Nat.mod_eq_of_lt room]

/-- All head and link reads after the physical writes. The old destination head
becomes the moved node's successor. The predecessor may be a list head. -/
theorem pointer_after (l : SatLayout) (m : Array UInt32) (f prev node next start width j : UInt32)
    (r : Regions l m) (ok : Admitted l m f prev node start width j)
    (distinct : f ≠ literal l m start j) (p : Pointer) (hp : p.valid l) :
    let dest := literal l m start j
    p.read l (relocate l m f prev node next (node &&& 1) start j) =
      if p = .head dest then node else if p = .link node then (Pointer.head dest).read l m
      else if p = predecessor f prev then next else p.read l m := by
  obtain ⟨store, heads, links, blocks, alloc⟩ := r
  obtain ⟨clause, suffix, inside, old, new, cur, sibling, pred⟩ := ok
  have top := l.learnt_at.toNat_lt
  have low := UInt32.le_iff_toNat_le.mp (UInt32.and_le_right (a := node) (b := 1))
  change (node &&& 1).toNat ≤ 1 at low
  have storeAddr (k : UInt32) (hk : k.toNat < width.toNat) :
      (l.store_at + start + k).toNat = l.store_at.toNat + start.toNat + k.toNat := by
    have first := add_addr l.store_at start (by omega)
    rw [add_addr _ _ (by rw [first]; omega), first]
  have inTables (q : Pointer) (hq : q.valid l) :
      l.watch_head_at.toNat ≤ q.addr l ∧ q.addr l < l.watch_block_at.toNat := by
    cases q <;> simp only [Pointer.valid, Pointer.addr] at * <;> omega
  let dest := literal l m start j
  let core := ((m.setIfInBounds (l.store_at + start + j).toNat f).setIfInBounds
    (l.store_at + start + (node &&& 1)).toNat dest).setIfInBounds
    (l.watch_block_at + (node ^^^ 1)).toNat dest
  have frame (q : Pointer) (hq : q.valid l) : core.getD (q.addr l) 0 = q.read l m := by
    have ⟨lo, hi⟩ := inTables q hq
    simp only [core, storeAddr j inside, storeAddr (node &&& 1) (by omega),
      add_addr l.watch_block_at (node ^^^ 1) (by omega), Pointer.read, Array.getD_eq_getD_getElem?,
      Array.getElem?_setIfInBounds_ne (show l.watch_block_at.toNat + (node ^^^ 1).toNat ≠ q.addr l by omega),
      Array.getElem?_setIfInBounds_ne (show l.store_at.toNat + start.toNat + (node &&& 1).toNat ≠ q.addr l by omega),
      Array.getElem?_setIfInBounds_ne (show l.store_at.toNat + start.toNat + j.toNat ≠ q.addr l by omega)]
  let cut := predecessor f prev
  have hc : cut.valid l := by by_cases h : prev = SAT_NONE <;> simp [cut, predecessor, h, Pointer.valid, old, pred]
  have hd : (Pointer.head dest).valid l := new
  have hn : (Pointer.link node).valid l := cur
  have uniq := @addr_inj l m ⟨store, heads, links, blocks, alloc⟩
  have diff : Pointer.head dest ≠ cut := by
    by_cases h : prev = SAT_NONE <;> simp [cut, predecessor, h, dest, Ne.symm distinct]
  have physical : relocate l m f prev node next (node &&& 1) start j =
      let unlinked := core.setIfInBounds (cut.addr l) next
      (unlinked.setIfInBounds ((Pointer.link node).addr l)
        (unlinked.getD ((Pointer.head dest).addr l) 0)).setIfInBounds ((Pointer.head dest).addr l) node := by
    have destAddr := add_addr l.watch_head_at dest (by dsimp [dest]; omega)
    have nodeAddr := add_addr l.watch_next_at node (by omega)
    by_cases h : prev = SAT_NONE
    · simp [cut, predecessor, h, relocate, core, Pointer.addr, dest, destAddr, nodeAddr,
        add_addr l.watch_head_at f (by omega)]
    · have := pred h
      simp [cut, predecessor, h, relocate, core, Pointer.addr, dest, destAddr, nodeAddr,
        add_addr l.watch_next_at prev (by omega)]
  change p.read l _ = if p = .head dest then _ else if p = .link node then _ else if p = cut then _ else _
  have room (q : Pointer) (hq : q.valid l) : q.addr l < m.size := by
    have := inTables q hq; omega
  rw [physical]
  dsimp only
  unfold Pointer.read
  simp (disch := simp only [core, Array.size_setIfInBounds]; first | exact room _ hd | exact room _ hn | exact room _ hc)
    only [read_set, uniq hp hd, uniq hp hn, uniq hp hc, uniq hd hc, if_neg diff, frame p hp,
      frame _ hd, Pointer.read]
  rfl


/-- The next pointers spell exactly this finite segment, up to its terminator. -/
def Chain (l : SatLayout) (m : Array UInt32) (stop : UInt32) : List UInt32 → Prop
  | [] => True
  | x :: xs => (Pointer.link x).valid l ∧ x ≠ SAT_NONE ∧
      (Pointer.link x).read l m = xs.headD stop ∧ Chain l m stop xs

private theorem head_append (xs ys : List UInt32) (stop : UInt32) :
    (xs ++ ys).headD stop = xs.headD (ys.headD stop) := by cases xs <;> rfl

private theorem chain_append (l : SatLayout) (m : Array UInt32) (stop : UInt32) (xs ys : List UInt32) :
    Chain l m stop (xs ++ ys) ↔ Chain l m (ys.headD stop) xs ∧ Chain l m stop ys := by
  induction xs with
  | nil => simp [Chain]
  | cons x xs ih => simp [Chain, ih, and_assoc]

private theorem chain_frame {l m out stop xs} (chain : Chain l m stop xs)
    (same : ∀ x ∈ xs, (Pointer.link x).valid l → x ≠ SAT_NONE →
      (Pointer.link x).read l out = (Pointer.link x).read l m) : Chain l out stop xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨valid, live, link, tail⟩ := chain
    exact ⟨valid, live, (same x (by simp) valid live).trans link,
      ih tail (fun y hy => same y (by simp [hy]))⟩

/-- Both the header and every reachable next pointer represent this list.
The empty list and the last node point to the production sentinel. -/
def Represents (l : SatLayout) (m : Array UInt32) (lit : UInt32) (xs : List UInt32) : Prop :=
  (Pointer.head lit).read l m = xs.headD SAT_NONE ∧ Chain l m SAT_NONE xs

/-- Locating the node via its actual predecessor fixes the source list after removal. -/
inductive RemoveAt (node : UInt32) : UInt32 → List UInt32 → List UInt32 → Prop where
  | head (tail : List UInt32) : RemoveAt node SAT_NONE (node :: tail) tail
  | after (prev : UInt32) (live : prev ≠ SAT_NONE) (pre tail : List UInt32) :
      RemoveAt node prev (pre ++ prev :: node :: tail) (pre ++ prev :: tail)

private theorem RemoveAt.member {node prev xs rest} (cut : RemoveAt node prev xs rest) : node ∈ xs := by
  cases cut <;> simp

private theorem RemoveAt.prev_mem {node prev xs rest} (cut : RemoveAt node prev xs rest) (h : prev ≠ SAT_NONE) :
    prev ∈ xs := by cases cut <;> simp_all

/-- Removing the located node from an acyclic list leaves every other node once
in its original order. The length decreases by exactly one. -/
theorem RemoveAt.contents {node prev xs rest} (cut : RemoveAt node prev xs rest) (unique : xs.Nodup) :
    rest.Nodup ∧ rest.length + 1 = xs.length ∧ ∀ n, n ∈ rest ↔ n ∈ xs ∧ n ≠ node := by
  cases cut with
  | head tail =>
    obtain ⟨absent, nodup⟩ := List.nodup_cons.mp unique
    refine ⟨nodup, rfl, ?_⟩
    intro n; simp only [List.mem_cons]; grind
  | after _ live pre tail =>
    obtain ⟨prefixUnique, suffixUnique, disjoint⟩ := List.nodup_append.mp unique
    obtain ⟨prevAway, tailUnique⟩ := List.nodup_cons.mp suffixUnique
    obtain ⟨nodeAway, tailUnique⟩ := List.nodup_cons.mp tailUnique
    constructor
    · exact List.nodup_append.mpr ⟨prefixUnique, List.nodup_cons.mpr ⟨fun h => prevAway (by simp [h]), tailUnique⟩,
        fun a ha b hb => disjoint a ha b (by simp only [List.mem_cons] at hb ⊢; grind)⟩
    · constructor
      · simp only [List.length_append, List.length_cons]; omega
      · intro n
        simp only [List.mem_append, List.mem_cons] at *
        grind

/-- A replacement accepted by the production scan differs from the watched
literal when the current assignment has falsified that watch. -/
theorem replacement_ne (l : SatLayout) (m : Array UInt32) (f start j : UInt32)
    (assigned : m.getD (l.assign_at + (f >>> (1 : UInt32))).toNat 0 ≠ 0)
    (falseWatch : m.getD (l.assign_at + (f >>> (1 : UInt32))).toNat 0 ≠ 1 + (f &&& 1))
    (eligible : available l m start j = true) : f ≠ literal l m start j := by
  intro same
  simp only [available, ← same, Bool.or_eq_true, beq_iff_eq] at eligible
  exact eligible.elim assigned falseWatch

/-- Moving a node preserves list reachability at every header. The source loses
exactly the located node, the destination gains it at its head, and all other
lists retain their order. The hypotheses describe the finite lists before the move. -/
theorem lists_after (l : SatLayout) (m : Array UInt32) (f prev node next start width j : UInt32)
    (regions : Regions l m) (ok : Admitted l m f prev node start width j)
    (distinct : f ≠ literal l m start j) (saved : (Pointer.link node).read l m = next)
    (table : UInt32 → List UInt32) (rest : List UInt32)
    (rep : ∀ lit, (Pointer.head lit).valid l → Represents l m lit (table lit))
    (acyclic : (table f).Nodup)
    (separate : ∀ lit, (Pointer.head lit).valid l → lit ≠ f →
      ∀ x ∈ table lit, x ∉ table f)
    (atNode : RemoveAt node prev (table f) rest) :
    let dest := literal l m start j
    let out := relocate l m f prev node next (node &&& 1) start j
    ∀ lit, (Pointer.head lit).valid l → Represents l out lit
      (if lit = dest then node :: table lit else if lit = f then rest else table lit) := by
  intro dest out
  have changeAt (p : Pointer) (v : p.valid l) : p.read l out =
      if p = .head dest then node else if p = .link node then (Pointer.head dest).read l m
      else if p = predecessor f prev then next else p.read l m :=
    pointer_after l m f prev node next start width j regions ok distinct p v
  have oldNe : f ≠ dest := distinct
  have old := rep f ok.oldHead
  have remains {xs stop} (chain : Chain l m stop xs)
      (away : ∀ x ∈ xs, x ≠ node ∧ (prev ≠ SAT_NONE → x ≠ prev)) : Chain l out stop xs := by
    apply chain_frame chain
    intro x hx valid _
    obtain ⟨hn, hp⟩ := away x hx
    have ne : Pointer.link x ≠ predecessor f prev := by
      by_cases head : prev = SAT_NONE <;> simp [predecessor, head, hp]
    simp only [changeAt (.link x) valid, reduceCtorEq, Pointer.link.injEq, hn, ne, if_false]
  have src : Represents l out f rest := by
    generalize ht : table f = xs at atNode old acyclic
    cases atNode with
    | head tail =>
      obtain ⟨_, v, live, nx, tailChain⟩ := old
      have no := (List.nodup_cons.mp acyclic).1
      constructor
      · calc
          _ = next := by rw [changeAt (.head f) ok.oldHead]; simp [predecessor, oldNe]
          _ = _ := saved.symm.trans nx
      · exact remains tailChain (fun x hx => ⟨fun eq => no (eq ▸ hx), fun bad => (bad rfl).elim⟩)
    | after _ live pre tail =>
      obtain ⟨oldHead, oldLinks⟩ := old
      obtain ⟨prefixLinks, pv, _, _, nv, nl, nx, tailLinks⟩ :=
        (chain_append _ _ _ _ _).mp oldLinks
      obtain ⟨_, uniqueTail, cross⟩ := List.nodup_append.mp acyclic
      obtain ⟨pAway, uniqueNode⟩ := List.nodup_cons.mp uniqueTail
      have nodeAway := (List.nodup_cons.mp uniqueNode).1
      have pNode : prev ≠ node := fun h => pAway (by simp [h])
      have sameHead : (Pointer.head f).read l out = (Pointer.head f).read l m := by
        rw [changeAt (.head f) ok.oldHead]; simp [oldNe, predecessor, live]
      constructor
      · simpa only [sameHead, head_append, List.headD_cons] using oldHead
      · apply (chain_append _ _ _ _ _).mpr
        refine ⟨remains prefixLinks (fun x hx => ⟨cross x hx node (by simp), fun _ => cross x hx prev (by simp)⟩), pv, live, ?_, ?_⟩
        · calc
            _ = next := by rw [changeAt (.link prev) pv]; simp [predecessor, live, pNode]
            _ = _ := saved.symm.trans nx
        · exact remains tailLinks (fun x hx => ⟨fun h => nodeAway (h ▸ hx),
            fun _ h => pAway (by simp [← h, hx])⟩)
  intro lit fits
  have others (hf : lit ≠ f) : Chain l out SAT_NONE (table lit) := by
    apply remains (rep lit fits).2
    intro x hx
    have dis := separate lit fits hf x hx
    exact ⟨fun eq => dis (eq ▸ atNode.member), fun live eq => dis (eq ▸ atNode.prev_mem live)⟩
  by_cases hd : lit = dest
  · subst lit
    have hf : dest ≠ f := Ne.symm distinct
    have nv : (Pointer.link node).valid l := ok.currentNode
    have live : node ≠ SAT_NONE := by
      have zone := regions.links
      have top := l.watch_block_at.toNat_lt
      have n := ok.currentNode
      intro e; simp [e, SAT_NONE] at n; omega
    simp only [if_true]
    refine ⟨?_, nv, live, ?_, others hf⟩
    · rw [changeAt (.head dest) fits]; simp
    · rw [changeAt (.link node) nv]; simpa only [reduceCtorEq, if_false, if_true] using (rep dest fits).1
  · by_cases hf : lit = f
    · subst lit; simpa [hd, dest] using src
    · have unchanged : (Pointer.head lit).read l out = (Pointer.head lit).read l m := by
        rw [changeAt (.head lit) fits]
        by_cases h : prev = SAT_NONE <;> simp [hd, predecessor, h, hf]
      simpa only [if_neg hd, if_neg hf] using
        (show Represents l out lit (table lit) from ⟨unchanged.trans (rep lit fits).1, others hf⟩)

end Oak.SATPropagation.WatchSearch.Relocation
