import Oak.Stdlib.CrdtSeqRefinement

/-!
# Oak.Stdlib.CrdtSeqSyncRefinement — the log of a sequence under anti-entropy

The `seq_sync_*` functions of `stdlib/crdt_sync.oak` (docs/spec/106-crdt.md
section 15.10) keep an insert in two log slots and do not store which side
of its parent the node is on. This module proves, over the extraction
(`CrdtExtracted.lean`), that nothing is lost by that:

* `side_of_ok`: for a well-formed node that is not deleted (what
  `seq_sync_record_insert` accepts), the flags are a function of the parent
  and the right origin: 0 when the right origin is the parent and that is
  not the root, `SEQ_RIGHT` otherwise.
* `seq_sync_op_insert`: `seq_sync_op` reads back, from the two slots
  `seq_sync_log` writes for an insert, exactly the node that was logged.
* `seq_sync_op_delete`: it reads back the id from the slot of a delete.

These are statements about the slot layout only. Nothing is proved here
about `seq_sync_send_changes`, `seq_sync_receive_changes`, the encoding of an operation or
the in-place join of a full state; `stdlib/VERIFICATION.md` lists them as
tested, not proved.
-/

namespace Oak.Stdlib.Crdt.SeqSyncRefinement

open Oak.Stdlib.Crdt.MergeRefinement
open Oak.Stdlib.Crdt.MutatorRefinement
open Oak.Stdlib.Crdt.SeqRefinement

/-- The side of a well-formed, undeleted node is determined by its parent
and its right origin. -/
theorem side_of_ok (n : SeqNode) (hok : nodeOk n = true) (hlive : isDeleted n = false) :
    (if ((n.parent != (0 : UInt64)) && (n.right == n.parent)) then (0 : UInt64) else SEQ_RIGHT)
      = n.flags := by
  have h := (nodeOk_iff n).mp hok
  have hflags : n.flags ≤ 3 := h.flags
  have hdel : n.flags &&& 2 = 0 := by
    unfold isDeleted SEQ_DELETED at hlive
    simpa using hlive
  by_cases hr : isRight n = true
  · have hone : n.flags = 1 := by
      have hbit : n.flags &&& 1 ≠ 0 := by
        unfold isRight SEQ_RIGHT at hr
        simpa using hr
      bv_decide (config := { timeout := 120 })
    have hcond : ((n.parent != (0 : UInt64)) && (n.right == n.parent)) = false := by
      rcases h.right_shape hr with h0 | hne
      · by_cases hp : n.parent = 0
        · simp [hp]
        · have : ¬ n.right = n.parent := by rw [h0]; exact fun e => hp e.symm
          simp [this]
      · simp [hne]
    rw [hcond, hone]
    rfl
  · have hr' : isRight n = false := by simpa using hr
    have hzero : n.flags = 0 := by
      have hbit : n.flags &&& 1 = 0 := by
        unfold isRight SEQ_RIGHT at hr'
        simpa using hr'
      bv_decide (config := { timeout := 120 })
    obtain ⟨hp, hrp⟩ := h.left_shape hr'
    have hcond : ((n.parent != (0 : UInt64)) && (n.right == n.parent)) = true := by
      simp [hp, hrp]
    rw [hcond, hzero]
    rfl

/-- The live mark is set in the first slot of an insert, whatever the
sequence number. -/
theorem live_marked (c : UInt64) : (((c ||| SYNC_LIVE) &&& SYNC_LIVE) != (0 : UInt64)) = true := by
  have h : (c ||| SYNC_LIVE) &&& SYNC_LIVE ≠ 0 := by
    unfold SYNC_LIVE
    bv_decide (config := { timeout := 120 })
  simpa using h

/-- `seq_sync_op` reads back the node `seq_sync_log` wrote for an insert:
the two slots at `at_` and `at_ + 1`, under any sequence number. -/
theorem seq_sync_op_insert (slots : Array SyncSlot) (at_ : UInt32) (c : UInt64) (n : SeqNode)
    (fuel : Nat) (hroom : at_.toNat + 1 < slots.size) (hsize : slots.size < 2 ^ 32)
    (hok : nodeOk n = true) (hlive : isDeleted n = false) :
    seq_sync_op
      ((slots.setIfInBounds at_.toNat
          ({ seq := (c ||| SYNC_LIVE), key := n.value, dot := n.id_ } : SyncSlot)).setIfInBounds
        (at_ + (1 : UInt32)).toNat ({ seq := c, key := n.parent, dot := n.right } : SyncSlot))
      at_ fuel = some ({ insert := true, node := n } : SeqOp) := by
  have h1 : (at_ + 1).toNat = at_.toNat + 1 := toNat_succ at_ (by omega)
  have hne : ¬ (at_.toNat + 1 = at_.toNat) := by omega
  have hlt : at_.toNat < slots.size := by omega
  have hside := side_of_ok n hok hlive
  unfold seq_sync_op
  simp only [getD_set, h1, Array.size_setIfInBounds, hne, hroom, hlt, and_self, and_true,
    ↓reduceIte, live_marked, Option.pure_def, hside]

/-- `seq_sync_op` reads back the id from the one slot of a delete, whose
sequence number has no live mark. -/
theorem seq_sync_op_delete (slots : Array SyncSlot) (at_ : UInt32) (c id : UInt64) (fuel : Nat)
    (hroom : at_.toNat < slots.size) (hc : c ≤ SYNC_SEQ_MAX) :
    seq_sync_op
      (slots.setIfInBounds at_.toNat ({ seq := c, key := (0 : UInt64), dot := id } : SyncSlot))
      at_ fuel
      = some ({ insert := false,
                node := ({ id_ := id, parent := 0, right := 0, value := 0, flags := 0 } : SeqNode) }
              : SeqOp) := by
  have hmark : ((c &&& SYNC_LIVE) != (0 : UInt64)) = false := by
    have h : c &&& SYNC_LIVE = 0 := by
      unfold SYNC_SEQ_MAX at hc
      unfold SYNC_LIVE
      bv_decide (config := { timeout := 120 })
    simpa using h
  unfold seq_sync_op seq_op_delete
  simp only [getD_set, hroom, and_self, ↓reduceIte, hmark, Bool.false_eq_true, Option.pure_def]

end Oak.Stdlib.Crdt.SeqSyncRefinement
