import Oak.Stdlib.CrdtSyncJoinRefinement

/-!
# Oak.Stdlib.CrdtSyncReceiveStateRefinement — receiving a full state

The extracted `sync_receive_state` and the state branch of `sync_receive_changes`
(`stdlib/crdt_sync.oak`), composed from the scan of a state message
(`CrdtSyncStateRefinement.lean`), the dot-store decoder
(`CrdtCodecDecodeRefinement.lean`) and the in-place join
(`CrdtSyncJoinRefinement.lean`).

* `msgState`: the state a scanned state message holds; `StateMsg.checked`:
  it is one `dots_valid` accepts, without a cloud.
* `StateOutcome`: what receiving the state `B` numbered `hi` does to a
  receiver. In the order the code decides:
  - another replica count than `len(vv)`, or a scratch vector of another
    length: `Err(.ShapeMismatch)`, nothing written;
  - more entries than the scratch holds: `Err(.Full)`, nothing written;
  - a join with more entries than the store holds: `Err(.Full)`, the
    entries and the vector as given (the scratch holds the decoded state);
  - otherwise a receipt, not `refused`, with `seen = hi`; the receiver's
    state is the join of its state with `B` (`dotsJoinState`, the join
    `dots_merge` computes); the log is as given when the join is the
    receiver's state, and cut at `next + 1` otherwise.
* `sync_receive_state_spec`: **`sync_receive_state` returns, and its
  outcome is `StateOutcome`**, for a receiver state with sorted entries.
* `StateOutcome.checked`: for a receiver state `dots_valid` accepts, the
  state after is again one, and denotes `DotStore.join` of the two.
* `sync_receive_state_accepted`: **`sync_receive_changes` on any state message
  `sync_scan` accepts**, with `seen < hi` and sequence numbers left: the
  call returns for every fuel from
  `2 * len(src) + len(entries) + len(scratch) + len(vv) + 32` on, the
  slots are returned as given, and the outcome is `StateOutcome` for the
  state the message holds.
* `sync_send_receive_state`: **`sync_send_changes` → `sync_receive_changes`.** The bytes a
  sender wrote for a counter below its log's base, received: the outcome is
  `StateOutcome` for the sender's state and the sender's `next`.

Lengths are `u32` in Oak: each array length below `2 ^ 32` is a hypothesis.
-/

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

namespace Oak.Stdlib.Crdt.SyncRefinement

open Oak.Stdlib.Crdt.MergeRefinement
open Oak.Stdlib.Crdt.MutatorRefinement
open Oak.Stdlib.Crdt.VarintRefinement
open Oak.Stdlib.Crdt.CodecRefinement

/-! ## The state a message holds -/

/-- The state a scanned state message holds. -/
def msgState (src : Array UInt8) (head : SyncHead) : DotsState :=
  ⟨entsOf (sub src head.at_.toNat) head.state, vvOf (sub src head.at_.toNat) head.state, []⟩

/-- The state of an accepted state message is one `dots_valid` accepts. -/
theorem StateMsg.checked {src : Array UInt8} {head : SyncHead} (h : StateMsg src head) :
    DotsChecked (msgState src head) := by
  have := h.accepted.checked
  rw [cloudOf_nil _ _ h.cloud] at this
  exact this

/-! ## The outcome -/

/-- **What receiving the state `B`, numbered `hi`, does.** `res` is the
result, the entries, the vector, the scratch and the scratch vector after
the call. -/
def StateOutcome (entries : Array Dotted) (count : UInt32) (vv : Array UInt64) (log : SyncLog) (hi : UInt64)
    (B : DotsState) (scratch : Array Dotted) (scratch_vv : Array UInt64)
    (res : Result_SyncReceipt_Error × Array Dotted × Array UInt64 × Array Dotted × Array UInt64) : Prop :=
  ((B.vv.size ≠ vv.size ∨ scratch_vv.size ≠ vv.size) ∧
      res = (.Err .ShapeMismatch, entries, vv, scratch, scratch_vv)) ∨
  (B.vv.size = vv.size ∧ scratch_vv.size = vv.size ∧ scratch.size < B.entries.length ∧
      res = (.Err .Full, entries, vv, scratch, scratch_vv)) ∨
  (B.vv.size = vv.size ∧ scratch_vv.size = vv.size ∧ B.entries.length ≤ scratch.size ∧
      entries.size < (dotsJoinState ⟨entries.toList.take count.toNat, vv, []⟩ B).entries.length ∧
      res.1 = .Err .Full ∧ res.2.1 = entries ∧ res.2.2.1 = vv) ∨
  (B.vv.size = vv.size ∧ scratch_vv.size = vv.size ∧ B.entries.length ≤ scratch.size ∧
      (dotsJoinState ⟨entries.toList.take count.toNat, vv, []⟩ B).entries.length ≤ entries.size ∧
      ∃ rc, res.1 = .Ok rc ∧ rc.seen = hi ∧ rc.refused = false ∧ res.2.1.size = entries.size ∧
        (⟨res.2.1.toList.take rc.count.toNat, res.2.2.1, []⟩ : DotsState) =
          dotsJoinState ⟨entries.toList.take count.toNat, vv, []⟩ B ∧
        ((dotsJoinState ⟨entries.toList.take count.toNat, vv, []⟩ B = ⟨entries.toList.take count.toNat, vv, []⟩ ∧
            rc.log = log) ∨
         (dotsJoinState ⟨entries.toList.take count.toNat, vv, []⟩ B ≠ ⟨entries.toList.take count.toNat, vv, []⟩ ∧
            rc.log = ⟨log.next + 1, log.next + 1, 0⟩)))

/-- **A received state leaves a valid state that denotes the join.** When
the receiver's state and the received state are ones `dots_valid` accepts,
the state a successful call leaves is again one, and is `DotStore.join` of
the two. -/
theorem StateOutcome.checked {entries : Array Dotted} {count : UInt32} {vv : Array UInt64} {log : SyncLog}
    {hi : UInt64} {B : DotsState} {scratch : Array Dotted} {scratch_vv : Array UInt64}
    {res : Result_SyncReceipt_Error × Array Dotted × Array UInt64 × Array Dotted × Array UInt64}
    (h : StateOutcome entries count vv log hi B scratch scratch_vv res)
    (ca : DotsChecked ⟨entries.toList.take count.toNat, vv, []⟩) (cb : DotsChecked B)
    (rc : SyncReceipt) (hok : res.1 = .Ok rc) :
    DotsChecked ⟨res.2.1.toList.take rc.count.toNat, res.2.2.1, []⟩ ∧
      dotsOf ⟨res.2.1.toList.take rc.count.toNat, res.2.2.1, []⟩ =
        DotStore.join (dotsOf ⟨entries.toList.take count.toNat, vv, []⟩) (dotsOf B) := by
  rcases h with ⟨_, hres⟩ | ⟨_, _, _, hres⟩ | ⟨_, _, _, _, hres, _⟩ | ⟨hv, _, _, _, rc', hres, _, _, _, hlive, _⟩
  · rw [hres] at hok; cases hok
  · rw [hres] at hok; cases hok
  · rw [hres] at hok; cases hok
  · rw [hres] at hok
    have : rc' = rc := by injection hok
    subst this
    rw [hlive]
    exact ⟨dotsJoinState_checked _ _ ca cb hv.symm,
      dotsJoinState_refines _ _ ca.1.entries_sorted cb.1.entries_sorted hv.symm⟩

/-! ## `sync_receive_state` -/

/-- **`sync_receive_state`, every outcome.** For the header of an accepted
state message and a receiver state with sorted entries inside its array,
the call returns and its outcome is `StateOutcome` for the state the
message holds. -/
theorem sync_receive_state_spec (entries : Array Dotted) (size : UInt32) (vv : Array UInt64) (log : SyncLog)
    (src : Array UInt8) (head : SyncHead) (scratch : Array Dotted) (scratch_vv : Array UInt64)
    (hs : src.size < 2 ^ 32) (hm : StateMsg src head) (he : entries.size < 2 ^ 32) (hv : vv.size < 2 ^ 32)
    (hsc : scratch.size < 2 ^ 32) (hsv : scratch_vv.size < 2 ^ 32) (hsize : size.toNat ≤ entries.size)
    (sa : EntriesSorted (entries.toList.take size.toNat)) (fuel : Nat)
    (hf : entries.size + scratch.size + vv.size + 12 ≤ fuel) :
    ∃ res, sync_receive_state entries size vv log src head scratch scratch_vv fuel = some res ∧
      StateOutcome entries size vv log head.hi (msgState src head) scratch scratch_vv res := by
  have hN := size_toUInt32 src hs
  have hsub : src.extract head.at_.toNat (src.size.toUInt32).toNat = sub src head.at_.toNat := by
    rw [hN]; rfl
  have hBv : (msgState src head).vv.size = head.state.actors.toNat := vvOf_size _ _
  have hBe : (msgState src head).entries.length = head.state.count.toNat := entsOf_length _ _
  have cb := hm.checked
  unfold sync_receive_state
  by_cases hshape : head.state.actors.toNat = vv.size ∧ scratch_vv.size = vv.size
  · obtain ⟨hact, hsvs⟩ := hshape
    have hb : ((head.state.actors != vv.size.toUInt32) || (scratch_vv.size.toUInt32 != vv.size.toUInt32)) =
        false := by
      rw [Bool.or_eq_false_iff, bne_eq_false_iff_eq, bne_eq_false_iff_eq]
      exact ⟨UInt32.toNat.inj (by rw [size_toUInt32 vv hv]; exact hact), by rw [hsvs]⟩
    simp only [hb, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
    by_cases hroom : head.state.count.toNat ≤ scratch.size
    · have hc2 : decide (head.state.count > scratch.size.toUInt32) = false :=
        decide_eq_false (fun h => by
          have : scratch.size.toUInt32 < head.state.count := h
          rw [UInt32.lt_iff_toNat_lt, size_toUInt32 scratch hsc] at this
          omega)
      have hcol := hm.accepted.head.columns
      have hSs : (sub src head.at_.toNat).size < 2 ^ 32 := by rw [sub_size]; omega
      obtain ⟨sc', sv', cl', efill, r1, r2, _⟩ := dots_fill_spec (sub src head.at_.toNat) head.state hSs hcol
        scratch scratch_vv (Array.replicate 1 (0 : UInt64)) hroom (by omega) (by rw [hm.cloud]; simp) fuel
        (by rw [hm.cloud]; have : (0 : UInt32).toNat = 0 := rfl; omega)
      have hsv' : sv' = vvOf (sub src head.at_.toNat) head.state := by
        rw [List.drop_eq_nil_of_le (by simp; omega), List.append_nil] at r2
        exact Array.toList_inj.mp r2
      have hsct : sc'.toList.take head.state.count.toNat = entsOf (sub src head.at_.toNat) head.state := by
        rw [r1, List.take_left' (entsOf_length _ _)]
      have hscs : sc'.size = scratch.size := by
        have := congrArg List.length r1
        rw [List.length_append, List.length_drop, entsOf_length, Array.length_toList, Array.length_toList] at this
        omega
      have hsvs' : sv'.size = vv.size := by rw [hsv', vvOf_size]; exact hact
      obtain ⟨k, ek, hk⟩ := sync_join_count_spec entries sc' vv sv' size head.state.count hv (by omega) hsize
        (by omega) fuel (by omega)
      rw [hsct, hsv'] at hk
      have hk64 : entries.size.toUInt32.toUInt64.toNat = entries.size := by
        rw [UInt32.toNat_toUInt64, size_toUInt32 entries he]
      simp only [hc2, Bool.false_eq_true, ↓reduceIte, hsub, efill, ek, Option.bind_some]
      by_cases hfit : (dotsJoinState ⟨entries.toList.take size.toNat, vv, []⟩ (msgState src head)).entries.length ≤
          entries.size
      · have hc3 : decide (k > entries.size.toUInt32.toUInt64) = false :=
          decide_eq_false (fun h => by
            have : entries.size.toUInt32.toUInt64 < k := h
            rw [UInt64.lt_iff_toNat_lt, hk64, hk] at this
            exact absurd hfit (by unfold msgState; omega))
        have cb' : DotsChecked ⟨sc'.toList.take head.state.count.toNat, sv', []⟩ := by
          rw [hsct, hsv']; exact cb
        obtain ⟨r, entries', vv', other', ejoin, h1, _, _, hlive, hch⟩ := sync_join_live entries sc' vv sv'
          size head.state.count he (by omega) hv hsvs' hsize (by omega) sa cb'.1.entries_sorted
          (by rw [hsct, hsv']; exact hfit) fuel (by omega)
        have hB : (⟨entsOf (sub src head.at_.toNat) head.state, vvOf (sub src head.at_.toNat) head.state, []⟩ :
            DotsState) = msgState src head := rfl
        rw [hsct, hsv', hB] at hlive
        simp only [hc3, Bool.false_eq_true, ↓reduceIte, ejoin, Option.bind_some]
        refine ⟨_, rfl, Or.inr (Or.inr (Or.inr ⟨by rw [hBv]; exact hact, hsvs, by rw [hBe]; exact hroom, hfit,
          _, rfl, rfl, rfl, h1, hlive, ?_⟩))⟩
        cases hc : r.changed with
        | false =>
          left
          refine ⟨?_, by simp⟩
          rw [← hlive]; exact hch.mp hc
        | true =>
          right
          refine ⟨fun hJ => ?_, by simp⟩
          have := hch.mpr (by rw [hlive]; exact hJ)
          rw [hc] at this; cases this
      · have hc3 : decide (k > entries.size.toUInt32.toUInt64) = true :=
          decide_eq_true (by
            show entries.size.toUInt32.toUInt64 < k
            rw [UInt64.lt_iff_toNat_lt, hk64, hk]
            unfold msgState at hfit; omega)
        simp only [hc3, ↓reduceIte, Option.bind_some]
        exact ⟨_, rfl, Or.inr (Or.inr (Or.inl ⟨by rw [hBv]; exact hact, hsvs, by rw [hBe]; exact hroom,
          by omega, rfl, rfl, rfl⟩))⟩
    · have hc2 : decide (head.state.count > scratch.size.toUInt32) = true :=
        decide_eq_true (by
          show scratch.size.toUInt32 < head.state.count
          rw [UInt32.lt_iff_toNat_lt, size_toUInt32 scratch hsc]; omega)
      simp only [hc2, ↓reduceIte, Option.bind_some]
      exact ⟨_, rfl, Or.inr (Or.inl ⟨by rw [hBv]; exact hact, hsvs, by rw [hBe]; omega, rfl⟩)⟩
  · have hb : ((head.state.actors != vv.size.toUInt32) || (scratch_vv.size.toUInt32 != vv.size.toUInt32)) =
        true := by
      rw [Bool.or_eq_true, bne_iff_ne, bne_iff_ne]
      by_cases h1 : head.state.actors.toNat = vv.size
      · right
        intro h
        apply hshape ⟨h1, ?_⟩
        have := congrArg UInt32.toNat h
        rw [size_toUInt32 scratch_vv hsv, size_toUInt32 vv hv] at this
        exact this
      · left
        intro h
        apply h1
        rw [h, size_toUInt32 vv hv]
    simp only [hb, ↓reduceIte, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
    refine ⟨_, rfl, Or.inl ⟨?_, rfl⟩⟩
    rw [hBv]
    by_cases h1 : head.state.actors.toNat = vv.size
    · exact Or.inr (fun h => hshape ⟨h1, h⟩)
    · exact Or.inl h1

/-! ## `sync_receive_changes` of a state message -/

/-- **`sync_receive_changes` on any state message it accepts.** For bytes that
`sync_scan` accepts as a state message, a receiver state with sorted
entries inside its array, a log inside its storage, `seen < hi` and a
sequence number left (`log.next < 2^63 - 1`): `sync_receive_changes` returns, for
every fuel from `2 * len(src) + len(entries) + len(scratch) + len(vv) + 32`
on; the slots are returned as given; and the outcome is `StateOutcome` for
the state the message holds. Nothing is assumed about who wrote the
bytes. -/
theorem sync_receive_state_accepted (src : Array UInt8) (hs : src.size < 2 ^ 32) (entries : Array Dotted)
    (count : UInt32) (vv : Array UInt64) (slots : Array SyncSlot) (log : SyncLog) (seen : UInt64)
    (scratch : Array Dotted) (scratch_vv : Array UInt64) (fuel : Nat) (head : SyncHead)
    (hscan : sync_scan src vv.size.toUInt32 fuel = some (.Ok head)) (hk : head.kind = ENC_SYNC_STATE)
    (he : entries.size < 2 ^ 32) (hv : vv.size < 2 ^ 32) (hsl : slots.size < 2 ^ 32)
    (hsc : scratch.size < 2 ^ 32) (hsv : scratch_vv.size < 2 ^ 32) (hcount : count.toNat ≤ entries.size)
    (hslots : log.slots.toNat ≤ slots.size) (sa : EntriesSorted (entries.toList.take count.toNat))
    (hseen : seen.toNat < head.hi.toNat) (hnext : log.next.toNat < 2 ^ 63 - 1)
    (hf : 2 * src.size + entries.size + scratch.size + vv.size + 32 ≤ fuel) :
    StateMsg src head ∧
    ∃ r entries' vv' scratch' scratch_vv',
      sync_receive_changes entries count vv slots log seen src scratch scratch_vv fuel =
        some (r, entries', vv', slots, scratch', scratch_vv') ∧
      StateOutcome entries count vv log head.hi (msgState src head) scratch scratch_vv
        (r, entries', vv', scratch', scratch_vv') := by
  have hm := sync_scan_state_of src hs _ fuel (by omega) head hscan hk
  refine ⟨hm, ?_⟩
  obtain ⟨res, eres, hout⟩ := sync_receive_state_spec entries count vv log src head scratch scratch_vv hs hm he
    hv hsc hsv hcount sa fuel (by omega)
  have hM : SYNC_SEQ_MAX.toNat = 2 ^ 63 - 1 := rfl
  have c1 : (decide (count > entries.size.toUInt32) || decide (log.slots > slots.size.toUInt32)) = false := by
    rw [Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have : entries.size.toUInt32 < count := h
      rw [UInt32.lt_iff_toNat_lt, size_toUInt32 entries he] at this; omega
    · have : slots.size.toUInt32 < log.slots := h
      rw [UInt32.lt_iff_toNat_lt, size_toUInt32 slots hsl] at this; omega
  have c2 : decide (head.lo > seen) = false :=
    decide_eq_false (fun h => by
      have : seen < head.lo := h
      rw [hm.lo, UInt64.lt_iff_toNat_lt] at this
      exact absurd this (by show ¬ seen.toNat < 0; omega))
  have c3 : decide (head.hi ≤ seen) = false :=
    decide_eq_false (fun h => by rw [UInt64.le_iff_toNat_le] at h; omega)
  have c4 : (decide (log.next ≥ SYNC_SEQ_MAX) ||
      ((head.kind == ENC_SYNC_DELTAS) && decide (head.hi - seen > SYNC_SEQ_MAX - log.next))) = false := by
    rw [Bool.or_eq_false_iff, decide_eq_false_iff_not, hk]
    refine ⟨fun h => ?_, rfl⟩
    have : SYNC_SEQ_MAX ≤ log.next := h
    rw [UInt64.le_iff_toNat_le, hM] at this; omega
  have c5 : (head.kind == ENC_SYNC_STATE) = true := by rw [hk]; rfl
  obtain ⟨r, entries', vv', scratch', scratch_vv'⟩ := res
  refine ⟨r, entries', vv', scratch', scratch_vv', ?_, hout⟩
  unfold sync_receive_changes
  simp only [hscan, c1, c2, c3, c4, c5, eres, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind,
    Option.bind_some, Option.pure_def]

/-- **`sync_send_changes` → `sync_receive_changes`: the receiver joins the sender's
state.** Whenever `sync_send_changes` succeeds for a counter below the base of a
log with `next ≤ 2^63 - 1`, the bytes it wrote, received by a replica with
sorted entries inside its array, a log inside its storage, a sequence
number left and `seen` below the sender's `next`: `sync_receive_changes` returns,
for every fuel from `2 * bytes + len(entries) + len(scratch) + len(vv) + 32`
on; the slots are as given; and the outcome is `StateOutcome` for the
sender's entries and vector, numbered with the sender's `next`. -/
theorem sync_send_receive_state (dst : Array UInt8) (sslots : Array SyncSlot) (slog : SyncLog) (acked : UInt64)
    (sentries : Array Dotted) (svv : Array UInt64) (heq : slog.slots = sslots.size.toUInt32)
    (hlo : acked < slog.base) (hhi : acked < slog.next) (hmax : slog.next.toNat ≤ 2 ^ 63 - 1)
    (hd : dst.size < 2 ^ 32) (hse : sentries.size < 2 ^ 32) (hsvv : svv.size < 2 ^ 32) (sfuel : Nat)
    (hsf : sentries.size + svv.size + 12 ≤ sfuel) (sent : SyncSent) (out : Array UInt8)
    (hsend : sync_send_changes dst sslots slog acked sentries svv sfuel = some (.Ok sent, out))
    (entries : Array Dotted) (count : UInt32) (vv : Array UInt64) (slots : Array SyncSlot) (log : SyncLog)
    (seen : UInt64) (scratch : Array Dotted) (scratch_vv : Array UInt64) (fuel : Nat)
    (he : entries.size < 2 ^ 32) (hv : vv.size < 2 ^ 32) (hsl : slots.size < 2 ^ 32)
    (hsc : scratch.size < 2 ^ 32) (hsv : scratch_vv.size < 2 ^ 32) (hcount : count.toNat ≤ entries.size)
    (hslots : log.slots.toNat ≤ slots.size) (sa : EntriesSorted (entries.toList.take count.toNat))
    (hseen : seen.toNat < slog.next.toNat) (hnext : log.next.toNat < 2 ^ 63 - 1)
    (hf : 2 * sent.bytes.toNat + entries.size + scratch.size + vv.size + 32 ≤ fuel) :
    sent.hi = slog.next ∧ sent.full = true ∧ DotsChecked (stateOf sentries svv #[]) ∧
    (out.extract 0 sent.bytes.toNat).toList = stateMsg slog.next sentries.toList svv.toList ∧
    ∃ r entries' vv' scratch' scratch_vv',
      sync_receive_changes entries count vv slots log seen (out.extract 0 sent.bytes.toNat) scratch scratch_vv fuel =
        some (r, entries', vv', slots, scratch', scratch_vv') ∧
      StateOutcome entries count vv log slog.next ⟨sentries.toList, svv, []⟩ scratch scratch_vv
        (r, entries', vv', scratch', scratch_vv') := by
  rcases sync_send_state_scan dst sslots slog acked sentries svv heq hlo hhi hmax hd hse hsvv sfuel hsf with
    ⟨_, hbad⟩ | ⟨_, _, hbad⟩ | ⟨hchk, n, out', hok, hn, hw, hbytes, hscan⟩
  · rw [hbad] at hsend; simp at hsend
  · rw [hbad] at hsend; simp at hsend
  · rw [hok] at hsend
    simp only [Option.some.injEq, Prod.mk.injEq, Result_SyncSent_Error.Ok.injEq] at hsend
    obtain ⟨hsent, hout⟩ := hsend
    subst hsent hout
    refine ⟨rfl, rfl, hchk, hbytes, ?_⟩
    have hsz : (out'.extract 0 n.toNat).size = n.toNat := by
      have := congrArg List.length hbytes
      rw [Array.length_toList] at this
      omega
    obtain ⟨head, hsc', hm, hhd, hE, hV, _, _⟩ := hscan vv.size.toUInt32 fuel (by
      show 2 * n.toNat + 32 ≤ fuel
      have : (⟨n, slog.next, true⟩ : SyncSent).bytes = n := rfl
      rw [this] at hf; omega)
    have hms : msgState (out'.extract 0 n.toNat) head = ⟨sentries.toList, svv, []⟩ := by
      unfold msgState; rw [hE, hV]
    obtain ⟨_, r, entries', vv', scratch', scratch_vv', hrecv, hout⟩ := sync_receive_state_accepted
      (out'.extract 0 n.toNat) (by rw [hsz]; exact n.toNat_lt) entries count vv slots log seen scratch scratch_vv
      fuel head hsc' hm.kind he hv hsl hsc hsv hcount hslots sa (by rw [hhd]; exact hseen) hnext (by
        rw [hsz]
        have : (⟨n, slog.next, true⟩ : SyncSent).bytes = n := rfl
        rw [this] at hf; omega)
    rw [hms, hhd] at hout
    exact ⟨r, entries', vv', scratch', scratch_vv', hrecv, hout⟩

/-! ## Instances -/

/-- **A state joined.** The receiver holds `(5, dot (1, 1))` under the
vector `(0, 1)`; the message is the state `(7, dot (0, 1))` under `(1, 0)`,
numbered 3. The receiver ends with both entries, the vector `(1, 1)`,
`seen = 3` and its log cut at 1. -/
theorem sync_receive_state_joins :
    (sync_receive_changes #[⟨5, 281474976710657⟩, default] 1 #[0, 1] #[] ⟨0, 0, 0⟩ 0
        #[1, 11, 3, 1, 8, 2, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 1] #[default] #[0, 0]
        40).map (fun p => (p.1, p.2.1.toList, p.2.2.1.toList)) =
      some (.Ok ⟨2, ⟨1, 1, 0⟩, 3, false⟩, [⟨5, 281474976710657⟩, ⟨7, 1⟩], [1, 1]) := by decide +kernel

/-- **A join that does not fit is `Full`, and the state is as it was.** The
same message at a store with room for one entry. -/
theorem sync_receive_state_full :
    (sync_receive_changes #[⟨5, 281474976710657⟩] 1 #[0, 1] #[] ⟨0, 0, 0⟩ 0
        #[1, 11, 3, 1, 8, 2, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 1] #[default] #[0, 0]
        40).map (fun p => (p.1, p.2.1.toList, p.2.2.1.toList)) =
      some (.Err .Full, [⟨5, 281474976710657⟩], [0, 1]) := by decide +kernel

/-- **`sync_receive_changes` does not check that the receiver's entries are
sorted** (outside `sync_receive_state_spec`: `EntriesSorted`). The store
holds `(9, dot 1)` then `(7, dot 2)`, out of order, under the vector `(2)`;
the message is the state `(7, dot 2)` under `(2)`. The join keeps
`(7, dot 2)`, which both sides hold; the call returns no entry. With the
two entries in order the same call keeps it
(`sync_receive_state_sorted`). -/
theorem sync_receive_state_unsorted :
    (sync_receive_changes #[⟨9, 1⟩, ⟨7, 2⟩] 2 #[2] #[] ⟨0, 0, 0⟩ 0
        #[1, 11, 3, 1, 8, 1, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 7, 0, 2] #[default] #[0]
        40).map (fun p => (p.1, p.2.2.1.toList)) =
      some (.Ok ⟨0, ⟨1, 1, 0⟩, 3, false⟩, [2]) := by decide +kernel

theorem sync_receive_state_sorted :
    (sync_receive_changes #[⟨7, 2⟩, ⟨9, 1⟩] 2 #[2] #[] ⟨0, 0, 0⟩ 0
        #[1, 11, 3, 1, 8, 1, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 7, 0, 2] #[default] #[0]
        40).map (fun p => (p.1, p.2.1.toList.take 1, p.2.2.1.toList)) =
      some (.Ok ⟨1, ⟨1, 1, 0⟩, 3, false⟩, [⟨7, 2⟩], [2]) := by decide +kernel

end Oak.Stdlib.Crdt.SyncRefinement
