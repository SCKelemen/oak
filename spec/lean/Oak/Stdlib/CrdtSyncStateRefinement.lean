import Oak.Stdlib.CrdtCodecDecodeRefinement

/-!
# Oak.Stdlib.CrdtSyncStateRefinement — the full-state message

Continues `CrdtSyncSendRefinement.lean` and `CrdtCodecDecodeRefinement.lean`
over the extracted `sync_send_state`, `sync_send_changes` and `sync_scan` of
`stdlib/crdt_sync.oak`, for the message a sender falls back to when its log
no longer reaches what the neighbor acknowledged (`docs/spec/106-crdt.md`
section 15, `01 0B hi` then the dot-store encoding of the state).

* `stateMsg`: the byte model — the version, the type, the shortest
  encoding of `hi`, then `encDots` of the state with an empty cloud.
* `sync_send_state_spec`: **every outcome of `sync_send_state`.** A state
  `dots_valid` refuses with an empty cloud is `Err(.Invalid)`; a
  destination shorter than `stateMsg` is `Err(.Full)`; both return the
  destination as it was. Otherwise `stateMsg` is written from position 0,
  every byte after it is as it was, and the result is its length, `hi` =
  `log.next` and `full`.
* `sync_send_state_outcomes`: the same for `sync_send_changes` with a counter below
  the log's base.
* `StateMsg`, `sync_scan_state_spec`: **`sync_scan` is total on an input
  that is not typed as deltas, and what it accepts as a state is canonical.**
  The header it returns has `lo = 0` and `0 < hi ≤ 2^63 - 1`; the embedded
  dot store is `Accepted` with an empty cloud; and the input is, byte for
  byte, `stateMsg` of `hi` and the state it holds.
* `sync_scan_state_of`: an accepted header of kind state is a `StateMsg`.
* `sync_scan_state_encoded`: `sync_scan` accepts `stateMsg hi` of every
  state `dots_valid` accepts without a cloud, for `0 < hi ≤ 2^63 - 1`,
  whatever `actors` is, and the state it then holds is that state.
* `sync_send_state_scan`: **`sync_send_changes` → `sync_scan`.** For a counter
  below the base of a log whose `next` is within `2^63 - 1`, the bytes
  `sync_send_changes` wrote are accepted by `sync_scan` with the state header for
  `log.next`, holding the sender's state.

Lengths are `u32` in Oak: each array length below `2 ^ 32` is a hypothesis.
-/

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

namespace Oak.Stdlib.Crdt.SyncRefinement

open Oak.Stdlib.Crdt.MergeRefinement
open Oak.Stdlib.Crdt.MutatorRefinement
open Oak.Stdlib.Crdt.VarintRefinement
open Oak.Stdlib.Crdt.CodecRefinement
open Oak.Stdlib.Varint (nbytes byteOf)

/-! ## The bytes of a state message -/

/-- **The bytes of a state message**: the version, the type, `hi`, then the
dot-store encoding of the state, whose cloud is empty. -/
def stateMsg (hi : UInt64) (es : List Dotted) (vv : List UInt64) : List UInt8 :=
  [1, 11] ++ encV hi ++ encDots es vv []

theorem stateMsg_length (hi : UInt64) (es : List Dotted) (vv : List UInt64) :
    (stateMsg hi es vv).length = 2 + (encV hi).length + (encDots es vv []).length := by
  simp [stateMsg]; omega

theorem flatMap_encEntry_le (l : List Dotted) : (l.flatMap encEntry).length ≤ 30 * l.length := by
  induction l with
  | nil => simp
  | cons e l ih =>
    have := encEntry_le e
    rw [List.flatMap_cons, List.length_append, List.length_cons]; omega

theorem encDots_le (es : List Dotted) (vv cloud : List UInt64) :
    (encDots es vv cloud).length ≤ 32 + 8 * vv.length + 8 * cloud.length + 30 * es.length := by
  have h1 := flatMap_encEntry_le (gaps 0 es)
  rw [gaps_length] at h1
  have a := encV_le (UInt64.ofNat vv.length)
  have b := encV_le (UInt64.ofNat cloud.length)
  have c := encV_le (UInt64.ofNat es.length)
  rw [encDots_length, encHead_length]; omega

/-- The bytes from `o` to the end, when they are `L`. -/
theorem sub_toList (src : Array UInt8) (o : Nat) (L : List UInt8) (h : At src o L)
    (hl : o + L.length = src.size) : (sub src o).toList = L := by
  apply toList_of_At
  · refine ⟨by rw [sub_size]; omega, fun j hj => ?_⟩
    rw [h.2 j hj, Nat.zero_add, sub_getD]
  · rw [sub_size]; omega

/-! ## `sync_send_state` -/

/-- **`sync_send_state`, every outcome.** For a state and a destination of
`u32` length: a state `dots_valid` refuses with an empty cloud is
`Err(.Invalid)`; a valid state whose message is longer than `dst` is
`Err(.Full)`; in both cases `dst` is returned as it was. Otherwise the
message is written from position 0, every byte after it is as it was, and
the result carries its length, `log.next` and `full`. -/
theorem sync_send_state_spec (dst : Array UInt8) (log : SyncLog) (entries : Array Dotted) (vv : Array UInt64)
    (hs : dst.size < 2 ^ 32) (he : entries.size < 2 ^ 32) (hv : vv.size < 2 ^ 32) (fuel : Nat)
    (hf : entries.size + vv.size + 12 ≤ fuel) :
    ∃ r dst', sync_send_state dst log entries vv fuel = some (r, dst') ∧
      ((¬ DotsChecked (stateOf entries vv #[]) ∧ r = .Err .Invalid ∧ dst' = dst) ∨
       (DotsChecked (stateOf entries vv #[]) ∧
          dst.size < (stateMsg log.next entries.toList vv.toList).length ∧ r = .Err .Full ∧ dst' = dst) ∨
       (DotsChecked (stateOf entries vv #[]) ∧ ∃ n : UInt32, r = .Ok ⟨n, log.next, true⟩ ∧
          n.toNat = (stateMsg log.next entries.toList vv.toList).length ∧
          Wrote dst dst' 0 (stateMsg log.next entries.toList vv.toList))) := by
  have hnone : vv.extract (0 : UInt32).toNat (0 : UInt32).toNat = #[] := by simp
  have hcl : (#[] : Array UInt64).size < 2 ^ 32 := by simp
  obtain ⟨ok, e1, hok⟩ := dots_valid_spec entries vv #[] he hv hcl fuel (by simp; omega)
  unfold sync_send_state
  simp only [hnone, e1, Option.bind_eq_bind, Option.bind_some]
  cases ok with
  | false =>
    refine ⟨_, _, rfl, Or.inl ⟨fun h => ?_, rfl, rfl⟩⟩
    exact absurd (hok.mpr h) (by decide)
  | true =>
    have hchk := hok.mp rfl
    obtain ⟨r3, e3, h3⟩ := enc_size_spec log.next fuel (by omega)
    rw [← encV_length] at h3
    obtain ⟨r4, e4, h4⟩ := dots_size_spec entries vv #[] he hv hcl fuel (by omega)
    have hd : dst.size.toUInt32.toUInt64.toNat = dst.size := by
      rw [UInt32.toNat_toUInt64, size_toUInt32 dst hs]
    have hE0 : (#[] : Array UInt64).toList = [] := rfl
    rw [hE0] at h4
    have hle := encDots_le entries.toList vv.toList []
    have hv10 := encV_le log.next
    have h2' : ENC_HEAD.toUInt64.toNat = 2 := rfl
    simp only [Array.length_toList, List.length_nil] at hle
    have hsum : (ENC_HEAD.toUInt64 + r3 + r4).toNat =
        (stateMsg log.next entries.toList vv.toList).length := by
      rw [stateMsg_length]
      simp only [UInt64.toNat_add, h2', h3, h4]
      omega
    simp only [e3, e4, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.bind_some]
    by_cases hfull : ENC_HEAD.toUInt64 + r3 + r4 > dst.size.toUInt32.toUInt64
    · simp only [hfull, decide_true, ↓reduceIte, Option.pure_def, Option.bind_some]
      refine ⟨_, _, rfl, Or.inr (Or.inl ⟨hchk, ?_, rfl, rfl⟩)⟩
      have : dst.size.toUInt32.toUInt64 < ENC_HEAD.toUInt64 + r3 + r4 := hfull
      rw [UInt64.lt_iff_toNat_lt, hd, hsum] at this
      exact this
    · have hfit : (stateMsg log.next entries.toList vv.toList).length ≤ dst.size := by
        have : ¬ dst.size.toUInt32.toUInt64 < ENC_HEAD.toUInt64 + r3 + r4 := hfull
        rw [UInt64.lt_iff_toNat_lt, hd, hsum] at this
        omega
      rw [stateMsg_length] at hfit
      have hp := encV_pos log.next
      have h22 : (2 : UInt32).toNat = 2 := rfl
      obtain ⟨d0, e0, w0⟩ := open_put_wrote dst ENC_SYNC_STATE (by omega) fuel
      have s0 : d0.size = dst.size := w0.1
      obtain ⟨at_, d1, e5, hat, w1⟩ := enc_put_wrote d0 (by omega) 2 log.next (by rw [h22]; omega) fuel
        (by omega)
      rw [h22] at hat w1
      have s1 : d1.size = dst.size := by rw [w1.1, s0]
      have hN1 : (d1.size.toUInt32).toNat = d1.size := size_toUInt32 d1 (by omega)
      have hrs : (d1.extract at_.toNat d1.size).size = dst.size - at_.toNat := by
        rw [Array.size_extract, s1]; omega
      obtain ⟨n, rest', e6, hn, w2⟩ := dots_put_spec (d1.extract at_.toNat d1.size) entries vv #[]
        (by omega) he hv hcl (by
          have : (#[] : Array UInt64).toList = [] := rfl
          rw [this, hrs]; omega) fuel (by simp; omega)
      have hE : (#[] : Array UInt64).toList = [] := rfl
      rw [hE] at hn w2
      have s2 : rest'.size = dst.size - at_.toNat := by rw [w2.1, hrs]
      have hwin : at_.toNat + rest'.size ≤ d1.size := by rw [s2, s1]; omega
      have hT : [1, ENC_SYNC_STATE.toUInt8] = ([1, 11] : List UInt8) := rfl
      rw [hT] at w0
      have wA := w0.trans w1 (by simp)
      have w3 : Wrote d1 ((d1.extract 0 at_.toNat ++ rest') ++ d1.extract (at_.toNat + rest'.size) d1.size)
          at_.toNat (encDots entries.toList vv.toList []) := by
        refine ⟨window_size d1 rest' at_.toNat hwin, ⟨?_, fun j hj => ?_⟩, fun j hj => ?_⟩
        · rw [window_size d1 rest' at_.toNat hwin, s1]; omega
        · rw [getD_window d1 rest' at_.toNat _ 0 hwin, if_pos (by omega), Nat.add_sub_cancel_left,
            w2.2.1.2 j hj, Nat.zero_add]
        · rw [getD_window d1 rest' at_.toNat _ 0 hwin]
          by_cases hin : at_.toNat ≤ j ∧ j < at_.toNat + rest'.size
          · rw [if_pos hin, w2.2.2 (j - at_.toNat) (Or.inr (by omega))]
            have := sub_getD d1 at_.toNat (j - at_.toNat)
            unfold sub at this
            rw [this]
            congr 1; omega
          · rw [if_neg hin]
      have wB := wA.trans w3 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
      have hsumN : (at_ + n).toNat = at_.toNat + n.toNat := by
        rw [UInt32.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
      simp only [hfull, decide_false, Bool.false_eq_true, ↓reduceIte, e0, e5, hN1, e6, Option.pure_def,
        Option.bind_some]
      refine ⟨_, _, rfl, Or.inr (Or.inr ⟨hchk, at_ + n, rfl, ?_, ?_⟩)⟩
      · rw [hsumN, stateMsg_length]; omega
      · simpa only [stateMsg, List.append_assoc] using wB

/-- **`sync_send_changes` with a counter below the log: every outcome.** The
outcomes of `sync_send_state_spec`, for the storage being exactly the
log's slots. -/
theorem sync_send_state_outcomes (dst : Array UInt8) (slots : Array SyncSlot) (log : SyncLog) (acked : UInt64)
    (entries : Array Dotted) (vv : Array UInt64) (heq : log.slots = slots.size.toUInt32)
    (hlo : acked < log.base) (hhi : acked < log.next)
    (hs : dst.size < 2 ^ 32) (he : entries.size < 2 ^ 32) (hv : vv.size < 2 ^ 32) (fuel : Nat)
    (hf : entries.size + vv.size + 12 ≤ fuel) :
    ∃ r dst', sync_send_changes dst slots log acked entries vv fuel = some (r, dst') ∧
      ((¬ DotsChecked (stateOf entries vv #[]) ∧ r = .Err .Invalid ∧ dst' = dst) ∨
       (DotsChecked (stateOf entries vv #[]) ∧
          dst.size < (stateMsg log.next entries.toList vv.toList).length ∧ r = .Err .Full ∧ dst' = dst) ∨
       (DotsChecked (stateOf entries vv #[]) ∧ ∃ n : UInt32, r = .Ok ⟨n, log.next, true⟩ ∧
          n.toNat = (stateMsg log.next entries.toList vv.toList).length ∧
          Wrote dst dst' 0 (stateMsg log.next entries.toList vv.toList))) := by
  rw [sync_send_eq_state (slots := slots) (log := log) (heq := heq) (hlo := hlo) (hhi := hhi)]
  exact sync_send_state_spec dst log entries vv hs he hv fuel hf

/-! ## `sync_scan` on a state message -/

/-- **What `sync_scan` accepts as a state.** The header says state, starts
at 0 and ends at a real sequence number; the embedded dot store, from the
header's position to the end, is `Accepted` and has no cloud; and the input
is, byte for byte, the state message of `hi` and the state it holds. -/
structure StateMsg (src : Array UInt8) (head : SyncHead) : Prop where
  kind : head.kind = ENC_SYNC_STATE
  lo : head.lo = 0
  pos : 0 < head.hi.toNat
  max : head.hi.toNat ≤ 2 ^ 63 - 1
  at_ : head.at_.toNat = 2 + (encV head.hi).length
  state : head.state = headAt (sub src head.at_.toNat)
  accepted : Accepted (sub src head.at_.toNat) head.state
  cloud : head.state.cloud = 0
  canonical : src.toList = stateMsg head.hi (entsOf (sub src head.at_.toNat) head.state)
    (vvOf (sub src head.at_.toNat) head.state).toList

theorem cloudOf_nil (src : Array UInt8) (h : DotsHead) (hc : h.cloud = 0) : cloudOf src h = #[] := by
  apply Array.eq_empty_of_size_eq_zero
  rw [cloudOf_size, hc]; rfl

/-- **`sync_scan` is total on an input that is not typed as deltas, and a
state it accepts is canonical.** -/
theorem sync_scan_state_spec (src : Array UInt8) (hs : src.size < 2 ^ 32) (actors : UInt32) (fuel : Nat)
    (hf : 2 * src.size + 32 ≤ fuel) (hk : ((src.getD 1 0).toUInt32 == ENC_SYNC_DELTAS) = false) :
    sync_scan src actors fuel = some (.Err .Invalid) ∨
      ∃ head, sync_scan src actors fuel = some (.Ok head) ∧ StateMsg src head := by
  have hN := size_toUInt32 src hs
  have hH : ENC_HEAD.toNat = 2 := rfl
  have hM : SYNC_SEQ_MAX.toNat = 2 ^ 63 - 1 := rfl
  have h00 : (0 : UInt32).toNat = 0 := rfl
  unfold sync_scan
  simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_some, hk, Bool.false_eq_true, ↓reduceIte,
    enc_get_eq src _ fuel (by omega), hN]
  by_cases hc1 : (decide (src.size.toUInt32 < ENC_HEAD) || (src.getD 0 0).toUInt32 != ENC_VERSION) = true
  · left
    simp only [hc1, ↓reduceIte]
  · simp only [hc1, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, bne_iff_ne, ne_eq, Decidable.not_not] at hc1
    obtain ⟨hlen, hver⟩ := hc1
    have hlen' : 2 ≤ src.size := by
      have : ¬ src.size.toUInt32.toNat < ENC_HEAD.toNat := fun h => hlen (UInt32.lt_iff_toNat_lt.mpr h)
      rw [hN, hH] at this; omega
    by_cases hst : ((src.getD 1 0).toUInt32 == ENC_SYNC_STATE) = true
    · simp only [hst, ↓reduceIte]
      generalize hg : getV src ENC_HEAD = g
      by_cases hc2 : ((g.next == 0 || g.value == 0) || decide (g.value > SYNC_SEQ_MAX)) = true
      · left
        simp only [hc2, ↓reduceIte]
      · simp only [hc2, Bool.false_eq_true, ↓reduceIte]
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hc2
        obtain ⟨⟨hnx, hv0⟩, hvm⟩ := hc2
        have hcan := getV_canon src hs ENC_HEAD (by rw [hg]; exact hnx)
        rw [hg, hH] at hcan
        obtain ⟨_, hAtV, hnext⟩ := hcan
        have hsub : src.extract g.next.toNat src.size = sub src g.next.toNat := rfl
        rw [hsub]
        have hss : (sub src g.next.toNat).size < 2 ^ 32 := by rw [sub_size]; omega
        rcases dots_scan_spec (sub src g.next.toNat) hss fuel (by rw [sub_size]; omega) with hscan | ⟨hscan, hacc⟩
        · left
          simp only [hscan, Option.bind_some]
        · simp only [hscan, Option.bind_some]
          by_cases hcl : (headAt (sub src g.next.toNat)).cloud = 0
          · right
            have hb : ((headAt (sub src g.next.toNat)).cloud != 0) = false := by rw [hcl]; rfl
            simp only [hb, Bool.false_eq_true, ↓reduceIte]
            refine ⟨_, rfl, ⟨rfl, rfl, ?_, ?_, hnext, rfl, hacc, hcl, ?_⟩⟩
            · show 0 < g.value.toNat
              have : g.value.toNat ≠ 0 := fun h => hv0 (UInt64.toNat.inj h)
              omega
            · show g.value.toNat ≤ 2 ^ 63 - 1
              have : ¬ SYNC_SEQ_MAX.toNat < g.value.toNat := fun h => hvm (UInt64.lt_iff_toNat_lt.mpr h)
              rw [hM] at this; omega
            · show src.toList = stateMsg g.value _ _
              have hcan2 := hacc.canonical
              rw [cloudOf_nil _ _ hcl] at hcan2
              have hE : (#[] : Array UInt64).toList = [] := rfl
              rw [hE] at hcan2
              have hb0 : src.getD 0 0 = 1 := by
                have := u8_of_u32 (src.getD 0 0) ENC_VERSION (by decide) hver
                rw [this]; rfl
              have hb1 : src.getD 1 0 = 11 := by
                have := u8_of_u32 (src.getD 1 0) ENC_SYNC_STATE (by decide) (beq_iff_eq.mp hst)
                rw [this]; rfl
              have hle : g.next.toNat ≤ src.size := by
                have := hAtV.1
                omega
              have hAtS : At src g.next.toNat (sub src g.next.toNat).toList := by
                refine ⟨by rw [Array.length_toList, sub_size]; omega, fun j hj => ?_⟩
                rw [Array.length_toList] at hj
                rw [toList_getElem? _ 0 j hj, sub_getD]
              have hlenS : (sub src g.next.toNat).toList.length = src.size - g.next.toNat := by
                rw [Array.length_toList, sub_size]
              apply toList_of_At
              · unfold stateMsg
                rw [← hcan2, At_append, At_append]
                refine ⟨⟨⟨by simp; omega, fun j hj => ?_⟩, hAtV⟩, At_pos hAtS (by simp; omega)⟩
                have hj' : j = 0 ∨ j = 1 := by simp at hj; omega
                rcases hj' with rfl | rfl
                · simp [hb0]
                · simp [hb1]
              · rw [stateMsg_length, ← hcan2, hlenS]; omega
          · left
            have hb : ((headAt (sub src g.next.toNat)).cloud != 0) = true := bne_iff_ne.mpr hcl
            simp only [hb, ↓reduceIte]
    · left
      have hst' : ((src.getD 1 0).toUInt32 == ENC_SYNC_STATE) = false := by simpa using hst
      simp only [hst', Bool.false_eq_true, ↓reduceIte, getV_zero, beq_self_eq_true, Bool.true_or]

/-- An accepted header of kind state is a `StateMsg`. -/
theorem sync_scan_state_of (src : Array UInt8) (hs : src.size < 2 ^ 32) (actors : UInt32) (fuel : Nat)
    (hf : 2 * src.size + 32 ≤ fuel) (head : SyncHead) (h : sync_scan src actors fuel = some (.Ok head))
    (hk : head.kind = ENC_SYNC_STATE) : StateMsg src head := by
  by_cases hd : ((src.getD 1 0).toUInt32 == ENC_SYNC_DELTAS) = true
  · exfalso
    unfold sync_scan at h
    simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_some, hd, ↓reduceIte,
      enc_get_eq src _ fuel (by omega)] at h
    split at h
    · simp at h
    · split at h
      · simp at h
      · unfold sync_scan_deltas at h
        simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_some, Option.bind_eq_some_iff] at h
        obtain ⟨p, _, h⟩ := h
        split at h
        · split at h
          · simp only [Option.some.injEq, Result_SyncHead_Error.Ok.injEq] at h
            rw [← h] at hk
            exact absurd (show ENC_SYNC_DELTAS = ENC_SYNC_STATE from hk) (by decide)
          · simp at h
        · simp at h
  · rcases sync_scan_state_spec src hs actors fuel hf (by simpa using hd) with he | ⟨head', he, hst⟩
    · rw [he] at h; simp at h
    · rw [he] at h
      simp only [Option.some.injEq, Result_SyncHead_Error.Ok.injEq] at h
      rw [← h]; exact hst

/-- **`sync_scan` accepts the state message of every checked state.** For
bytes that are exactly `stateMsg hi` of a state `dots_valid` accepts without
a cloud, with `0 < hi ≤ 2^63 - 1`, `sync_scan` returns the state header
whatever `actors` is, and the state it holds is that state. -/
theorem sync_scan_state_encoded (src : Array UInt8) (hs : src.size < 2 ^ 32) (hi : UInt64)
    (entries : Array Dotted) (vv : Array UInt64) (hchk : DotsChecked (stateOf entries vv #[]))
    (hsrc : src.toList = stateMsg hi entries.toList vv.toList) (hpos : 0 < hi.toNat)
    (hmax : hi.toNat ≤ 2 ^ 63 - 1) (actors : UInt32) (fuel : Nat) (hf : 2 * src.size + 32 ≤ fuel) :
    ∃ head, sync_scan src actors fuel = some (.Ok head) ∧ StateMsg src head ∧ head.hi = hi ∧
      entsOf (sub src head.at_.toNat) head.state = entries.toList ∧
      vvOf (sub src head.at_.toNat) head.state = vv ∧
      head.state.actors.toNat = vv.size ∧ head.state.count.toNat = entries.size := by
  have hN := size_toUInt32 src hs
  have hH : ENC_HEAD.toNat = 2 := rfl
  have hM : SYNC_SEQ_MAX.toNat = 2 ^ 63 - 1 := rfl
  have hAt := At_of_toList src _ hsrc
  have hsize : src.size = (stateMsg hi entries.toList vv.toList).length := by
    rw [← hsrc, Array.length_toList]
  rw [stateMsg_length] at hsize
  unfold stateMsg at hAt
  rw [At_append, At_append] at hAt
  obtain ⟨⟨hhead, hV⟩, hD⟩ := hAt
  simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at hV hD
  have hb0 : src.getD 0 0 = 1 := by
    have := hhead.2 0 (by simp)
    simpa using this.symm
  have hb1 : src.getD 1 0 = 11 := by
    have := hhead.2 1 (by simp)
    simpa using this.symm
  obtain ⟨n1, hg1, hn1⟩ := getV_at src hs ENC_HEAD (by decide) hi (by rw [hH]; exact hV)
  rw [hH] at hn1
  have hp1 := encV_pos hi
  have hsubL : (sub src n1.toNat).toList = encDots entries.toList vv.toList (#[] : Array UInt64).toList :=
    sub_toList src n1.toNat _ (At_pos hD (by omega)) (by
      have : (#[] : Array UInt64).toList = [] := rfl
      rw [this]; omega)
  have hss : (sub src n1.toNat).size < 2 ^ 32 := by rw [sub_size]; omega
  obtain ⟨hscan, hE, hVV, hC, fa, fc, fm⟩ := dots_scan_encoded (sub src n1.toNat) hss entries vv #[] hchk hsubL
    fuel (by rw [sub_size]; omega)
  have hcl : (headAt (sub src n1.toNat)).cloud = 0 := UInt32.toNat.inj (by rw [fc]; rfl)
  have hk : ((src.getD 1 0).toUInt32 == ENC_SYNC_DELTAS) = false := by rw [hb1]; decide
  have hres : sync_scan src actors fuel =
      some (.Ok ⟨ENC_SYNC_STATE, 0, hi, n1, headAt (sub src n1.toNat)⟩) := by
    have hc1 : decide (src.size.toUInt32 < ENC_HEAD) = false :=
      decide_eq_false (by rw [UInt32.lt_iff_toNat_lt, hN, hH]; omega)
    have hv : ((1 : UInt8).toUInt32 != ENC_VERSION) = false := by decide
    have hst : ((11 : UInt8).toUInt32 == ENC_SYNC_STATE) = true := by decide
    have hkd : ((11 : UInt8).toUInt32 == ENC_SYNC_DELTAS) = false := by decide
    have hc2 : (n1 == 0) = false := beq_eq_false_iff_ne.mpr (ne_zero_of_pos n1 (by omega))
    have hc3 : (hi == 0) = false := beq_eq_false_iff_ne.mpr (fun h => by rw [h] at hpos; exact absurd hpos (by decide))
    have hc4 : decide (hi > SYNC_SEQ_MAX) = false :=
      decide_eq_false (fun h => by
        have : SYNC_SEQ_MAX.toNat < hi.toNat := UInt64.lt_iff_toNat_lt.mp h
        rw [hM] at this; omega)
    have hb : ((headAt (sub src n1.toNat)).cloud != 0) = false := by rw [hcl]; rfl
    have hsub : src.extract n1.toNat src.size = sub src n1.toNat := rfl
    unfold sync_scan
    simp only [hc1, hb0, hb1, hv, hst, hkd, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      enc_get_eq src _ fuel (by omega), hg1, hc2, hc3, hc4, hN, hsub, hscan, hb, Option.bind_eq_bind,
      Option.bind_some, Option.pure_def]
  rcases sync_scan_state_spec src hs actors fuel hf hk with he | ⟨head', he, hst⟩
  · rw [he] at hres; simp at hres
  · rw [he] at hres
    simp only [Option.some.injEq, Result_SyncHead_Error.Ok.injEq] at hres
    subst hres
    exact ⟨_, he, hst, rfl, hE, hVV, fa, fm⟩

/-- **`sync_send_changes` → `sync_scan`: the receiver reads the state that was
sent.** For a counter below the base of a log whose `next` is within
`2^63 - 1` (the invariant `Refines` has it), `sync_send_changes` does one of three
things: it refuses a state `dots_valid` refuses (`Invalid`), or a
destination shorter than the message (`Full`), in both cases returning the
destination as given; or it writes `stateMsg log.next` of the state, and
then `sync_scan` of exactly the bytes written returns the state header for
`log.next`, whatever `actors` is, and the dot store it holds is the
sender's entries and vector. -/
theorem sync_send_state_scan (dst : Array UInt8) (slots : Array SyncSlot) (log : SyncLog) (acked : UInt64)
    (entries : Array Dotted) (vv : Array UInt64) (heq : log.slots = slots.size.toUInt32)
    (hlo : acked < log.base) (hhi : acked < log.next) (hmax : log.next.toNat ≤ 2 ^ 63 - 1)
    (hs : dst.size < 2 ^ 32) (he : entries.size < 2 ^ 32) (hv : vv.size < 2 ^ 32) (fuel : Nat)
    (hf : entries.size + vv.size + 12 ≤ fuel) :
    (¬ DotsChecked (stateOf entries vv #[]) ∧
      sync_send_changes dst slots log acked entries vv fuel = some (.Err .Invalid, dst)) ∨
    (DotsChecked (stateOf entries vv #[]) ∧ dst.size < (stateMsg log.next entries.toList vv.toList).length ∧
      sync_send_changes dst slots log acked entries vv fuel = some (.Err .Full, dst)) ∨
    (DotsChecked (stateOf entries vv #[]) ∧ ∃ (n : UInt32) (out : Array UInt8),
      sync_send_changes dst slots log acked entries vv fuel = some (.Ok ⟨n, log.next, true⟩, out) ∧
      n.toNat = (stateMsg log.next entries.toList vv.toList).length ∧
      Wrote dst out 0 (stateMsg log.next entries.toList vv.toList) ∧
      (out.extract 0 n.toNat).toList = stateMsg log.next entries.toList vv.toList ∧
      ∀ (actors : UInt32) (fuel' : Nat), 2 * n.toNat + 32 ≤ fuel' →
        ∃ head, sync_scan (out.extract 0 n.toNat) actors fuel' = some (.Ok head) ∧
          StateMsg (out.extract 0 n.toNat) head ∧ head.hi = log.next ∧
          entsOf (sub (out.extract 0 n.toNat) head.at_.toNat) head.state = entries.toList ∧
          vvOf (sub (out.extract 0 n.toNat) head.at_.toNat) head.state = vv ∧
          head.state.actors.toNat = vv.size ∧ head.state.count.toNat = entries.size) := by
  obtain ⟨r, dst', hsend, hcases⟩ := sync_send_state_outcomes dst slots log acked entries vv heq hlo hhi hs he hv
    fuel hf
  rcases hcases with ⟨hbad, hr, hd⟩ | ⟨hchk, hshort, hr, hd⟩ | ⟨hchk, n, hr, hn, hw⟩
  · exact Or.inl ⟨hbad, by rw [hsend, hr, hd]⟩
  · exact Or.inr (Or.inl ⟨hchk, hshort, by rw [hsend, hr, hd]⟩)
  · refine Or.inr (Or.inr ⟨hchk, n, dst', by rw [hsend, hr], hn, hw, ?_, ?_⟩)
    · have := extract_of_wrote dst dst' _ hw
      rw [← hn] at this; exact this
    · intro actors fuel' hf'
      have hsrc := extract_of_wrote dst dst' _ hw
      rw [← hn] at hsrc
      have hsz : (dst'.extract 0 n.toNat).size = n.toNat := by
        rw [Array.size_extract]
        have h1 := hw.1
        have := hw.2.1.1
        omega
      have hpos : 0 < log.next.toNat := by
        have := UInt64.lt_iff_toNat_lt.mp hhi
        omega
      exact sync_scan_state_encoded (dst'.extract 0 n.toNat) (by rw [hsz]; exact n.toNat_lt) log.next entries vv
        hchk hsrc hpos hmax actors fuel' (by rw [hsz]; exact hf')

end Oak.Stdlib.Crdt.SyncRefinement
