-------------------------------- MODULE AESeq --------------------------------
(* The sequence: Fugue (Weidner and Kleppmann, "The Art of the Fugue",       *)
(* arXiv:2305.00583v3, section 4, Algorithm 1). A state is a set of nodes    *)
(* [id, parent, side] and the set of deleted ids; ids are <<replica,         *)
(* counter>> and the root is <<0, 0>>. Elements carry no value here: an      *)
(* element is its id.                                                        *)
(*                                                                           *)
(* Join is Lean `Seq.lattice` (CrdtSeqLaws.lean): the union of the nodes and *)
(* the union of the deletions; Oak `seq_merge`. The insert and the delete    *)
(* are Lean `Seq.insert` and `Seq.delete`, the join with the delta (Oak      *)
(* `seq_insert`, `seq_delete`). Order is the document order that Oak         *)
(* `seq_index` computes and the mutators maintain; the Lean model says       *)
(* nothing about it, so the properties of the order below are checked here,  *)
(* on bounded instances, and tested (compiler/e2e_stdlib_crdt_seq_test.go),  *)
(* not proved.                                                               *)
EXTENDS Naturals, FiniteSets, Sequences
CONSTANTS Replicas, MaxOps
VARIABLES state, net, seen, log

Root == <<0, 0>>

Bottom == [nodes |-> {}, dead |-> {}]

Join(a, b) == [nodes |-> a.nodes \cup b.nodes, dead |-> a.dead \cup b.dead]

\* Ids in lexicographic order of (replica, counter): Oak compares the packed
\* dot, actor in the high bits.
IdLess(a, b) == a[1] < b[1] \/ (a[1] = b[1] /\ a[2] < b[2])

RECURSIVE SortedIds(_)
SortedIds(I) ==
  IF I = {} THEN <<>>
  ELSE LET m == CHOOSE x \in I : \A y \in I : y = x \/ IdLess(x, y)
       IN <<m>> \o SortedIds(I \ {m})

\* The children of p on one side, as ids in id order (section 4.1).
Kids(s, p, side) == SortedIds({n.id : n \in {m \in s.nodes : m.parent = p /\ m.side = side}})

\* The traversal: the left children's subtrees, the node, the right
\* children's subtrees. Deleted nodes are included.
RECURSIVE Walk(_, _), WalkAll(_, _)
Walk(s, p) ==
  WalkAll(s, Kids(s, p, "L")) \o (IF p = Root THEN <<>> ELSE <<p>>) \o WalkAll(s, Kids(s, p, "R"))
WalkAll(s, ids) == IF ids = <<>> THEN <<>> ELSE Walk(s, Head(ids)) \o WalkAll(s, Tail(ids))

Order(s) == Walk(s, Root)

\* The document: the order without the deleted nodes (Oak `seq_read`).
Visible(s) == SelectSeq(Order(s), LAMBDA i : i \notin s.dead)

\* The position of an id in a sequence that contains it; the root is 0.
Pos(ord, id) == IF id = Root THEN 0 ELSE CHOOSE i \in 1..Len(ord) : ord[i] = id

NextId(r, s) == <<r, Cardinality({n \in s.nodes : n.id[1] = r}) + 1>>

\* Algorithm 1, lines 21 to 29, for an insert after the p-th visible element
\* (p = 0: at the front). `left` is that element or the root, `right` the
\* node after it in the order that includes deleted nodes (Root: none). The
\* new node is a right child of `left` when `left` has no right child, and a
\* left child of `right` otherwise.
InsertDelta(r, s, p) ==
  LET ord == Order(s)
      vis == Visible(s)
      left == IF p = 0 THEN Root ELSE vis[p]
      at == Pos(ord, left)
      right == IF at < Len(ord) THEN ord[at + 1] ELSE Root
      node == IF Kids(s, left, "R") = <<>> THEN [id |-> NextId(r, s), parent |-> left, side |-> "R"]
              ELSE [id |-> NextId(r, s), parent |-> right, side |-> "L"]
  IN [delta |-> [nodes |-> {node}, dead |-> {}],
      meta |-> [kind |-> "ins", id |-> node.id, left |-> left, right |-> right]]

DeleteDelta(s, p) ==
  [delta |-> [nodes |-> {}, dead |-> {Visible(s)[p]}],
   meta |-> [kind |-> "del", id |-> Visible(s)[p], left |-> Root, right |-> Root]]

Deltas(r, s, id) ==
  {InsertDelta(r, s, p) : p \in 0..Len(Visible(s))} \cup {DeleteDelta(s, p) : p \in 1..Len(Visible(s))}

\* The reading of a state against the events delivered to it. Every
\* delivered element is in the order exactly once; the document is exactly
\* the delivered elements that no delivered delete names, each once; and
\* every element lies after the neighbor it was inserted after and before
\* the neighbor it was inserted before (intention preservation: the strong
\* list specification of the paper, Theorem 1, on this instance). That the
\* document is a function of the delivered events alone is SEC.
Agrees(s, events) ==
  LET ord == Order(s)
      vis == Visible(s)
      ins == {e \in events : e.meta.kind = "ins"}
      insIds == {e.meta.id : e \in ins}
      delIds == {e.meta.id : e \in {d \in events : d.meta.kind = "del"}}
  IN /\ Len(ord) = Cardinality(insIds)
     /\ {ord[i] : i \in 1..Len(ord)} = insIds
     /\ Len(vis) = Cardinality(insIds \ delIds)
     /\ {vis[i] : i \in 1..Len(vis)} = insIds \ delIds
     /\ \A e \in ins :
          /\ Pos(ord, e.meta.left) < Pos(ord, e.meta.id)
          /\ e.meta.right # Root => Pos(ord, e.meta.id) < Pos(ord, e.meta.right)

INSTANCE AntiEntropy

\* Forward non-interleaving (the paper's Definition 2, as restated in
\* docs/notes/crdt-research-2026-11.md, Decision 4): if `left` is the left
\* origin of b, and b comes earlier in the order than every other element
\* with that left origin, then b directly follows `left`. A run typed
\* forward is a chain of such elements, so nothing concurrent can come
\* between two of its consecutive characters.
Forward(s, events) ==
  LET ord == Order(s)
      ins == {e \in events : e.meta.kind = "ins"}
  IN \A b \in ins :
       (\A c \in ins : c.meta.left = b.meta.left => Pos(ord, b.meta.id) <= Pos(ord, c.meta.id))
         => Pos(ord, b.meta.id) = Pos(ord, b.meta.left) + 1

NonInterleaving == \A r \in Replicas : Forward(state[r], Delivered(r))
=============================================================================
