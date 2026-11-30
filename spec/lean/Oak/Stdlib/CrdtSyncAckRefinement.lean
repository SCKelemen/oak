import Oak.Stdlib.CrdtSyncReceiveRefinement
import Oak.Stdlib.CrdtVarintRefinement

/-!
# Oak.Stdlib.CrdtSyncAckRefinement — the acknowledgement round trip

Over the extracted `sync_ack_encode` and `sync_ack` of
`stdlib/crdt_sync.oak`, with the LEB128 round trip of
`CrdtVarintRefinement.lean`.

* `sync_ack_round_trip`: in a destination with room, `sync_ack_encode`
  writes `3 + nbytes seen` bytes and nothing after them, and `sync_ack` on
  exactly those bytes returns `ackOf`: what section 15.5 of
  `docs/spec/106-crdt.md` says an acknowledgement of that `seen` and
  `refused` means to the sender. With `sync_ack_spec` this turns the
  statements about the number an acknowledgement carries into statements
  about the receipt it was built from.
* `sync_ack_encode_full`: a destination without that room is refused with
  `Full` and returned as given.
-/

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

namespace Oak.Stdlib.Crdt.SyncRefinement

open Oak.Stdlib.Crdt.MergeRefinement
open Oak.Stdlib.Crdt.MutatorRefinement
open Oak.Stdlib.Crdt.VarintRefinement
open Oak.Stdlib.Varint (nbytes byteOf)

theorem prefix_size (a : Array UInt8) (n : Nat) (hn : n ≤ a.size) : (a.extract 0 n).size = n := by
  simp; omega

theorem prefix_getD (a : Array UInt8) (n j : Nat) (hj : j < n) (hn : n ≤ a.size) :
    (a.extract 0 n).getD j 0 = a.getD j 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_extract]
  rw [if_pos (by omega)]
  simp

/-- What an acknowledgement of `seen` and `refused` means to a sender whose
counter for the neighbor is `acked` and whose log is `log` (section 15.5):
invalid when it acknowledges a change the sender has not made; the
reported number when the neighbor refused; the greater of the two
otherwise. -/
def ackOf (log : SyncLog) (acked seen : UInt64) (refused : Bool) : Result_SyncAcked_Error :=
  if seen > log.next then .Err .Invalid
  else if refused then .Ok ⟨seen, true⟩
  else .Ok ⟨if acked < seen then seen else acked, false⟩

/-- **The acknowledgement round trip.** In a destination with room
(`3 + ` the LEB128 length of `seen`), `sync_ack_encode` writes that many
bytes and nothing after them, and `sync_ack` on exactly those bytes reads
the `seen` and `refused` that were written: it returns `ackOf`. -/
theorem sync_ack_round_trip (dst : Array UInt8) (hs : dst.size < 2 ^ 32) (seen : UInt64) (refused : Bool)
    (hfit : 3 + nbytes seen.toNat ≤ dst.size) (log : SyncLog) (acked : UInt64) (fuel : Nat) (hf : 12 ≤ fuel) :
    ∃ len dst', sync_ack_encode dst seen refused fuel = some (.Ok len, dst') ∧
      len.toNat = 3 + nbytes seen.toNat ∧ dst'.size = dst.size ∧
      (∀ j, len.toNat ≤ j → dst'.getD j 0 = dst.getD j 0) ∧
      sync_ack log acked (dst'.extract 0 len.toNat) fuel = some (ackOf log acked seen refused) := by
  have hpos := Varint.nbytes_pos seen.toNat
  have hten := Varint.nbytes_le_ten seen.toNat (UInt64.toNat_lt seen)
  have hN := size_toUInt32 dst hs
  have hH : ENC_HEAD.toNat = 2 := rfl
  obtain ⟨n, hn, hnn⟩ := enc_size_spec seen fuel (by omega)
  have hcd : decide (ENC_HEAD.toUInt64 + n + 1 > dst.size.toUInt32.toUInt64) = false := by
    apply decide_eq_false
    show ¬ dst.size.toUInt32.toUInt64 < ENC_HEAD.toUInt64 + n + 1
    rw [UInt64.lt_iff_toNat_lt, UInt32.toNat_toUInt64, hN, UInt64.toNat_add, UInt64.toNat_add,
      UInt32.toNat_toUInt64, hH, hnn, show (1 : UInt64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (a := 2 + nbytes seen.toNat) (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  generalize hd1 : (dst.setIfInBounds 0 ENC_VERSION.toUInt8).setIfInBounds 1 ENC_SYNC_ACK.toUInt8 = d1
  have hopen : enc_open_put dst ENC_SYNC_ACK fuel = some (ENC_HEAD, d1) := by rw [← hd1]; rfl
  have hsz1 : d1.size = dst.size := by rw [← hd1]; simp
  have hread1 : ∀ j, d1.getD j 0 = if j = 0 then ENC_VERSION.toUInt8 else if j = 1 then ENC_SYNC_ACK.toUInt8
      else dst.getD j 0 := by
    intro j
    rw [← hd1, getD_set, getD_set, Array.size_setIfInBounds]
    by_cases h1 : j = 1
    · rw [if_pos (show 1 = j ∧ 1 < dst.size by omega), if_neg (show ¬ j = 0 by omega), if_pos h1]
    · rw [if_neg (show ¬ (1 = j ∧ 1 < dst.size) by omega)]
      by_cases h0 : j = 0
      · rw [if_pos (show 0 = j ∧ 0 < dst.size by omega), if_pos h0]
      · rw [if_neg (show ¬ (0 = j ∧ 0 < dst.size) by omega), if_neg h0, if_neg h1]
  obtain ⟨nx, d2, hput, hnx, hsz2, hread2⟩ := enc_put_spec d1 (by rw [hsz1]; exact hs) ENC_HEAD seen
    (by rw [hsz1, hH]; omega) fuel (by omega)
  rw [hH] at hnx hread2
  generalize hd3 : d2.setIfInBounds nx.toNat (if refused then (1 : UInt8) else 0) = d3
  have hsz3 : d3.size = dst.size := by rw [← hd3, Array.size_setIfInBounds, hsz2, hsz1]
  have hread3 : ∀ j, d3.getD j 0 = if j = nx.toNat then (if refused then (1 : UInt8) else 0) else d2.getD j 0 := by
    intro j
    rw [← hd3, getD_set]
    by_cases hj : j = nx.toNat
    · rw [if_pos (show nx.toNat = j ∧ nx.toNat < d2.size by omega), if_pos hj]
    · rw [if_neg (show ¬ (nx.toNat = j ∧ nx.toNat < d2.size) by omega), if_neg hj]
  have hlen : (nx + 1).toNat = 3 + nbytes seen.toNat := by rw [toNat_succ nx (by omega)]; omega
  refine ⟨nx + 1, d3, ?_, hlen, hsz3, fun j hj => ?_, ?_⟩
  · unfold sync_ack_encode
    simp only [hn, Option.bind_eq_bind, Option.bind_some, hcd, Bool.false_eq_true, ↓reduceIte, hopen, hput,
      Option.pure_def, hd3]
  · rw [hread3 j, if_neg (by omega), hread2 j, if_neg (by omega), hread1 j, if_neg (by omega), if_neg (by omega)]
  · -- the bytes sent
    generalize hsrc : d3.extract 0 (nx + 1).toNat = src
    have hssz : src.size = 3 + nbytes seen.toNat := by
      rw [← hsrc, prefix_size _ _ (by rw [hsz3]; omega), hlen]
    have hsget : ∀ j, j < 3 + nbytes seen.toNat → src.getD j 0 = d3.getD j 0 := by
      intro j hj
      rw [← hsrc, prefix_getD _ _ _ (by omega) (by rw [hsz3]; omega)]
    have hs0 : src.getD 0 0 = ENC_VERSION.toUInt8 := by
      rw [hsget 0 (by omega), hread3, if_neg (by omega), hread2, if_neg (by omega), hread1, if_pos rfl]
    have hs1 : src.getD 1 0 = ENC_SYNC_ACK.toUInt8 := by
      rw [hsget 1 (by omega), hread3, if_neg (by omega), hread2, if_neg (by omega), hread1,
        if_neg (by omega), if_pos rfl]
    have hsf : src.getD nx.toNat 0 = if refused then (1 : UInt8) else 0 := by
      rw [hsget _ (by omega), hread3, if_pos rfl]
    have hopen2 : enc_open src ENC_SYNC_ACK fuel = some ENC_HEAD := by
      unfold enc_open
      have h1 : decide (src.size.toUInt32 ≥ ENC_HEAD) = true := by
        apply decide_eq_true
        show ENC_HEAD ≤ src.size.toUInt32
        rw [UInt32.le_iff_toNat_le, size_toUInt32 src (by omega), hH]; omega
      rw [h1, hs0, hs1]
      rfl
    obtain ⟨nx', hget, hnx'⟩ := enc_get_encoded src (by omega) ENC_HEAD (by decide) seen (by rw [hH]; omega)
      (fun j hj => by
        rw [hH, hsget _ (by omega), hread3, if_neg (by omega), hread2, if_pos (by omega)]
        congr 2; omega) fuel hf
    have : nx' = nx := UInt32.toNat.inj (by rw [hnx', hnx, hH])
    subst this
    have hc1 : (nx' == 0) = false := by
      rw [beq_eq_false_iff_ne]; intro he; rw [he] at hnx
      have h0 : (0 : UInt32).toNat = 0 := rfl
      omega
    have hc2 : (nx' + 1 != src.size.toUInt32) = false := by
      rw [bne_eq_false_iff_eq]
      apply UInt32.toNat.inj
      rw [size_toUInt32 src (by omega), hssz, hlen]
    unfold sync_ack
    simp only [hopen2, hget, Option.bind_eq_bind, Option.bind_some, hc1, hc2, hsf, Bool.false_or, Option.pure_def]
    unfold ackOf
    cases refused with
    | true =>
      by_cases hgt : seen > log.next
      · simp [hgt]
      · simp [hgt]
    | false =>
      by_cases hgt : seen > log.next
      · simp [hgt]
      · simp only [hgt, max_merge]
        by_cases hlt : acked < seen <;> simp [hlt]

/-- **A destination that is short is refused** with `Full`, and returned
as given. -/
theorem sync_ack_encode_full (dst : Array UInt8) (hs : dst.size < 2 ^ 32) (seen : UInt64) (refused : Bool)
    (hshort : dst.size < 3 + nbytes seen.toNat) (fuel : Nat) (hf : 10 ≤ fuel) :
    sync_ack_encode dst seen refused fuel = some (.Err .Full, dst) := by
  have hten := Varint.nbytes_le_ten seen.toNat (UInt64.toNat_lt seen)
  have hN := size_toUInt32 dst hs
  have hH : ENC_HEAD.toNat = 2 := rfl
  obtain ⟨n, hn, hnn⟩ := enc_size_spec seen fuel hf
  have hcd : decide (ENC_HEAD.toUInt64 + n + 1 > dst.size.toUInt32.toUInt64) = true := by
    apply decide_eq_true
    show dst.size.toUInt32.toUInt64 < ENC_HEAD.toUInt64 + n + 1
    rw [UInt64.lt_iff_toNat_lt, UInt32.toNat_toUInt64, hN, UInt64.toNat_add, UInt64.toNat_add,
      UInt32.toNat_toUInt64, hH, hnn, show (1 : UInt64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (a := 2 + nbytes seen.toNat) (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  unfold sync_ack_encode
  simp only [hn, Option.bind_eq_bind, Option.bind_some, hcd, ↓reduceIte, Option.pure_def]

end Oak.Stdlib.Crdt.SyncRefinement
