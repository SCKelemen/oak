import Oak.Stdlib.CrdtExtracted
import Oak.Stdlib.CrdtSetLaws

/-!
# Oak.Stdlib.CrdtCodecLaws — the canonical encoding of the `crdt` package

`stdlib/crdt_codec.oak` encodes each state type of the package to bytes
(`docs/spec/106-crdt.md` section 14). Two levels, kept apart.

**A hand-written model of the simplest types** (namespace `Codec`): bytes
are natural numbers below 256 and integers are unbounded naturals.

* `leb` / `unleb`: unsigned LEB128 and its reader, which refuses a
  truncated integer and a non-minimal one. `unleb_leb`: reading an encoded
  integer gives it back and consumes exactly its bytes. `leb_unleb`: the
  bytes the reader accepts are the encoding of the value it returns, so each
  value has one accepted spelling.
* `encodeWords` / `decodeWords`: the word vectors (G-Counter, PN-Counter,
  bounded counter, under a shape predicate on the word count):
  header, count, words. `decodeWords_encodeWords` and
  `encodeWords_decodeWords`: the two round trips. The decoder accepts only
  the whole input (`decodeWords` matches an empty remainder), so a trailing
  byte is refused.
* `encodeFixed` / `decodeFixed`: the LWW register (three integers) and the
  max/min register (one), with the same two theorems.
* `gaps` / `ungaps`: a strictly increasing list as its first element and
  the differences minus one. `ungaps_gaps`, `gaps_ungaps`, `asc_ungaps`:
  the two are inverse, and every list of gaps is some strictly increasing
  list, which is why the format needs no "not increasing" refusal.
* `encodeSet` / `decodeSet`: the G-Set. `decodeSet_encodeSet`,
  `encodeSet_decodeSet` (what is accepted is strictly increasing and
  encodes back to the input), and `encodeSet_canonical`: two strictly
  sorted lists with the same members have the same bytes (by `Sorted.ext`).

What the model leaves out, and the tests cover instead
(`compiler/e2e_stdlib_crdt_codec_test.go`, the `Fuzz` targets of
`examples/crdt/codec_test.oak`): the 64-bit width (an integer of more than
ten bytes, a gap that would pass `2^64 - 1`), and that the Oak loops
compute these functions. The LWW-Element-Set, the dot store and the
sequence are not modeled.

**Over the extraction of the Oak source**: the failure frames at the end of
this file. A decoder or an encoder that reports an error returns every
destination unchanged, for every input and every fuel.
-/

namespace Oak.Stdlib.Crdt.Codec

/-! ## LEB128 -/

/-- Unsigned LEB128: seven bits per byte, least significant group first,
the high bit set on every byte but the last. -/
def leb (n : Nat) : List Nat :=
  if n < 128 then [n] else (n % 128 + 128) :: leb (n / 128)
termination_by n
decreasing_by omega

/-- The reader: the value and the bytes after it. A continuation byte must
be followed by an integer that is not zero, which is exactly the minimal
form: `80 00` spells 0, which `00` already spells. -/
def unleb : List Nat → Option (Nat × List Nat)
  | [] => none
  | b :: rest =>
    if b < 128 then some (b, rest)
    else
      match unleb rest with
      | some (v, tail) => if v = 0 then none else some (b - 128 + 128 * v, tail)
      | none => none

/-- Reading an encoded integer gives it back and leaves what followed. -/
theorem unleb_leb (n : Nat) (rest : List Nat) : unleb (leb n ++ rest) = some (n, rest) := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [leb]
    by_cases h : n < 128
    · simp [h, unleb]
    · have hq : n / 128 < n := by omega
      have h1 : ¬ (n % 128 + 128 < 128) := by omega
      have h2 : n / 128 ≠ 0 := by omega
      simp only [h, if_false, List.cons_append, unleb, h1, ih (n / 128) hq, h2]
      congr 2
      omega

/-- **One spelling per value.** Whatever the reader accepts is the encoding
of the value it returns, followed by the bytes it leaves. -/
theorem leb_unleb : ∀ (bs : List Nat) (v : Nat) (rest : List Nat),
    (∀ b, b ∈ bs → b < 256) → unleb bs = some (v, rest) → bs = leb v ++ rest := by
  intro bs
  induction bs with
  | nil => intro v rest _ h; simp [unleb] at h
  | cons b tail ih =>
    intro v rest hb h
    simp only [unleb] at h
    by_cases hlow : b < 128
    · simp only [hlow, if_true, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1, ← h.2, leb]
      simp [hlow]
    · simp only [hlow, if_false] at h
      cases hu : unleb tail with
      | none => simp [hu] at h
      | some p =>
        obtain ⟨w, t⟩ := p
        simp only [hu] at h
        by_cases hz : w = 0
        · simp [hz] at h
        · simp only [hz, if_false, Option.some.injEq, Prod.mk.injEq] at h
          have htail := ih w t (fun x hx => hb x (List.mem_cons_of_mem _ hx)) hu
          have hbyte : b < 256 := hb b List.mem_cons_self
          rw [← h.1, ← h.2, leb]
          have hbig : ¬ (b - 128 + 128 * w < 128) := by omega
          have hrem : (b - 128 + 128 * w) % 128 + 128 = b := by omega
          have hquo : (b - 128 + 128 * w) / 128 = w := by omega
          simp only [hbig, if_false, hrem, hquo, List.cons_append, htail]

/-! ## Several integers -/

/-- The integers of a list, one after another. -/
def putMany : List Nat → List Nat
  | [] => []
  | w :: ws => leb w ++ putMany ws

/-- Reads `k` integers: their values and the bytes after them. -/
def getMany : Nat → List Nat → Option (List Nat × List Nat)
  | 0, bs => some ([], bs)
  | k + 1, bs =>
    match unleb bs with
    | some (v, rest) =>
      match getMany k rest with
      | some (vs, tail) => some (v :: vs, tail)
      | none => none
    | none => none

theorem getMany_putMany (ws rest : List Nat) :
    getMany ws.length (putMany ws ++ rest) = some (ws, rest) := by
  induction ws with
  | nil => simp [getMany, putMany]
  | cons w ws ih =>
    simp only [List.length_cons, getMany, putMany, List.append_assoc, unleb_leb, ih]

theorem putMany_getMany : ∀ (k : Nat) (bs ws rest : List Nat),
    (∀ b, b ∈ bs → b < 256) → getMany k bs = some (ws, rest) →
      bs = putMany ws ++ rest ∧ ws.length = k := by
  intro k
  induction k with
  | zero =>
    intro bs ws rest _ h
    simp only [getMany, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1, ← h.2]
    simp [putMany]
  | succ k ih =>
    intro bs ws rest hb h
    simp only [getMany] at h
    cases hu : unleb bs with
    | none => simp [hu] at h
    | some p =>
      obtain ⟨v, after⟩ := p
      simp only [hu] at h
      cases hg : getMany k after with
      | none => simp [hg] at h
      | some q =>
        obtain ⟨vs, tail⟩ := q
        simp only [hg, Option.some.injEq, Prod.mk.injEq] at h
        have hsplit := leb_unleb bs v after hb hu
        have hafter : ∀ b, b ∈ after → b < 256 := by
          intro b hmem
          apply hb
          rw [hsplit]
          exact List.mem_append_right _ hmem
        have hrest := ih after vs tail hafter hg
        rw [← h.1, ← h.2]
        refine ⟨?_, by simp [hrest.2]⟩
        rw [hsplit, hrest.1]
        simp [putMany]

/-! ## Word vectors: G-Counter, PN-Counter, bounded counter -/

/-- Version byte, type byte, the word count, the words. `shape` is the
type's condition on the word count (any, even, `n*n + n`); the encoder is
used on states that satisfy it. -/
def encodeWords (tag : Nat) (ws : List Nat) : List Nat :=
  1 :: tag :: (leb ws.length ++ putMany ws)

/-- The decoder: the header, the count, that many words, a count of the
right shape, and nothing after. -/
def decodeWords (tag : Nat) (shape : Nat → Bool) : List Nat → Option (List Nat)
  | version :: type :: body =>
    if version = 1 ∧ type = tag then
      match unleb body with
      | some (k, rest) =>
        match getMany k rest with
        | some (ws, []) => if shape k then some ws else none
        | _ => none
      | none => none
    else none
  | _ => none

/-- **Decoding an encoding gives the state back.** -/
theorem decodeWords_encodeWords (tag : Nat) (shape : Nat → Bool) (ws : List Nat)
    (ok : shape ws.length = true) : decodeWords tag shape (encodeWords tag ws) = some ws := by
  have h := getMany_putMany ws []
  simp only [List.append_nil] at h
  simp [decodeWords, encodeWords, unleb_leb, h, ok]

/-- **What is accepted encodes back to the input**, byte for byte, and has
the type's shape: the decoder accepts exactly the encodings. -/
theorem encodeWords_decodeWords (tag : Nat) (shape : Nat → Bool) (bs ws : List Nat)
    (bytes : ∀ b, b ∈ bs → b < 256) (h : decodeWords tag shape bs = some ws) :
    encodeWords tag ws = bs ∧ shape ws.length = true := by
  match bs, h with
  | version :: type :: body, h =>
    simp only [decodeWords] at h
    by_cases hd : version = 1 ∧ type = tag
    · simp only [hd, and_self, if_true] at h
      have hbody : ∀ b, b ∈ body → b < 256 :=
        fun b hb => bytes b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))
      cases hu : unleb body with
      | none => simp [hu] at h
      | some p =>
        obtain ⟨k, rest⟩ := p
        simp only [hu] at h
        have hsplit := leb_unleb body k rest hbody hu
        have hrest : ∀ b, b ∈ rest → b < 256 := by
          intro b hmem
          apply hbody
          rw [hsplit]
          exact List.mem_append_right _ hmem
        cases hg : getMany k rest with
        | none => simp [hg] at h
        | some q =>
          obtain ⟨vs, tail⟩ := q
          cases tail with
          | cons x xs => simp [hg] at h
          | nil =>
            simp only [hg] at h
            by_cases hs : shape k = true
            · simp only [hs, if_true, Option.some.injEq] at h
              have hmany := putMany_getMany k rest vs [] hrest hg
              subst h
              refine ⟨?_, by rw [hmany.2]; exact hs⟩
              simp only [encodeWords, hd.1, hd.2, hmany.2]
              rw [hsplit, hmany.1]
              simp
            · simp [hs] at h
    · simp [hd] at h

/-! ## Registers: a fixed number of integers -/

/-- Version byte, type byte, the integers: three for an LWW register (its
timestamp, actor and value), one for a max or min register. -/
def encodeFixed (tag : Nat) (ws : List Nat) : List Nat := 1 :: tag :: putMany ws

def decodeFixed (tag k : Nat) : List Nat → Option (List Nat)
  | version :: type :: body =>
    if version = 1 ∧ type = tag then
      match getMany k body with
      | some (ws, []) => some ws
      | _ => none
    else none
  | _ => none

theorem decodeFixed_encodeFixed (tag : Nat) (ws : List Nat) :
    decodeFixed tag ws.length (encodeFixed tag ws) = some ws := by
  have h := getMany_putMany ws []
  simp only [List.append_nil] at h
  simp [decodeFixed, encodeFixed, h]

theorem encodeFixed_decodeFixed (tag k : Nat) (bs ws : List Nat)
    (bytes : ∀ b, b ∈ bs → b < 256) (h : decodeFixed tag k bs = some ws) :
    encodeFixed tag ws = bs ∧ ws.length = k := by
  match bs, h with
  | version :: type :: body, h =>
    simp only [decodeFixed] at h
    by_cases hd : version = 1 ∧ type = tag
    · simp only [hd, and_self, if_true] at h
      have hbody : ∀ b, b ∈ body → b < 256 :=
        fun b hb => bytes b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))
      cases hg : getMany k body with
      | none => simp [hg] at h
      | some q =>
        obtain ⟨vs, tail⟩ := q
        cases tail with
        | cons x xs => simp [hg] at h
        | nil =>
          simp only [hg, Option.some.injEq] at h
          have hmany := putMany_getMany k body vs [] hbody hg
          subst h
          refine ⟨?_, hmany.2⟩
          simp only [encodeFixed, hd.1, hd.2]
          rw [hmany.1]
          simp
    · simp [hd] at h

/-! ## Strictly increasing runs as gaps -/

/-- `ascFrom prev xs`: `xs` is strictly increasing and above `prev`. -/
def ascFrom (prev : Nat) : List Nat → Prop
  | [] => True
  | x :: xs => prev < x ∧ ascFrom x xs

/-- Strictly increasing. -/
def asc : List Nat → Prop
  | [] => True
  | x :: xs => ascFrom x xs

def gapsFrom (prev : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => (x - prev - 1) :: gapsFrom x xs

/-- The first element, then each difference from the predecessor minus
one. -/
def gaps : List Nat → List Nat
  | [] => []
  | x :: xs => x :: gapsFrom x xs

def ungapsFrom (prev : Nat) : List Nat → List Nat
  | [] => []
  | g :: gs => (prev + g + 1) :: ungapsFrom (prev + g + 1) gs

/-- The running sums that undo `gaps`. -/
def ungaps : List Nat → List Nat
  | [] => []
  | g :: gs => g :: ungapsFrom g gs

theorem ungapsFrom_gapsFrom : ∀ (xs : List Nat) (prev : Nat), ascFrom prev xs →
    ungapsFrom prev (gapsFrom prev xs) = xs := by
  intro xs
  induction xs with
  | nil => intro prev _; rfl
  | cons x xs ih =>
    intro prev h
    have hx : prev + (x - prev - 1) + 1 = x := by have := h.1; omega
    simp only [gapsFrom, ungapsFrom, hx, ih x h.2]

theorem gapsFrom_ungapsFrom : ∀ (gs : List Nat) (prev : Nat),
    gapsFrom prev (ungapsFrom prev gs) = gs := by
  intro gs
  induction gs with
  | nil => intro prev; rfl
  | cons g gs ih =>
    intro prev
    have hg : prev + g + 1 - prev - 1 = g := by omega
    simp only [ungapsFrom, gapsFrom, hg, ih (prev + g + 1)]

theorem ascFrom_ungapsFrom : ∀ (gs : List Nat) (prev : Nat), ascFrom prev (ungapsFrom prev gs) := by
  intro gs
  induction gs with
  | nil => intro prev; trivial
  | cons g gs ih =>
    intro prev
    exact ⟨by omega, ih (prev + g + 1)⟩

/-- A strictly increasing list is recovered from its gaps. -/
theorem ungaps_gaps (xs : List Nat) (h : asc xs) : ungaps (gaps xs) = xs := by
  cases xs with
  | nil => rfl
  | cons x xs => simp only [gaps, ungaps, ungapsFrom_gapsFrom xs x h]

/-- Every list of gaps is the gaps of the list it expands to. -/
theorem gaps_ungaps (gs : List Nat) : gaps (ungaps gs) = gs := by
  cases gs with
  | nil => rfl
  | cons g gs => simp only [ungaps, gaps, gapsFrom_ungapsFrom gs g]

/-- Every list of gaps expands to a strictly increasing list: the format
has no encoding of a list that is not one. -/
theorem asc_ungaps (gs : List Nat) : asc (ungaps gs) := by
  cases gs with
  | nil => trivial
  | cons g gs => exact ascFrom_ungapsFrom gs g

theorem ascFrom_of_pairwise : ∀ (xs : List Nat) (prev : Nat),
    (prev :: xs).Pairwise (· < ·) → ascFrom prev xs := by
  intro xs
  induction xs with
  | nil => intro prev _; trivial
  | cons x xs ih =>
    intro prev h
    have hp := List.pairwise_cons.mp h
    exact ⟨hp.1 x List.mem_cons_self, ih x hp.2⟩

/-- The package's sorted layout (`gset_valid`) is `asc`. -/
theorem asc_of_pairwise (xs : List Nat) (h : xs.Pairwise (· < ·)) : asc xs := by
  cases xs with
  | nil => trivial
  | cons x xs => exact ascFrom_of_pairwise xs x h

/-! ## G-Set -/

def gsetTag : Nat := 6

/-- The G-Set: the word-vector layout over the gaps of the sorted
elements. -/
def encodeSet (xs : List Nat) : List Nat := encodeWords gsetTag (gaps xs)

def decodeSet (bs : List Nat) : Option (List Nat) :=
  (decodeWords gsetTag (fun _ => true) bs).map ungaps

/-- **Decoding the encoding of a set gives the set back.** -/
theorem decodeSet_encodeSet (xs : List Nat) (h : asc xs) : decodeSet (encodeSet xs) = some xs := by
  simp [decodeSet, encodeSet, decodeWords_encodeWords, ungaps_gaps xs h]

/-- **What is accepted is a strictly increasing set and encodes back to
the input.** -/
theorem encodeSet_decodeSet (bs xs : List Nat) (bytes : ∀ b, b ∈ bs → b < 256)
    (h : decodeSet bs = some xs) : encodeSet xs = bs ∧ asc xs := by
  simp only [decodeSet, Option.map_eq_some_iff] at h
  obtain ⟨gs, hgs, hxs⟩ := h
  have hback := encodeWords_decodeWords gsetTag (fun _ => true) bs gs bytes hgs
  rw [← hxs]
  exact ⟨by rw [encodeSet, gaps_ungaps]; exact hback.1, asc_ungaps gs⟩

/-- **Canonical.** Two strictly sorted lists that hold the same elements,
whatever histories produced them, have the same bytes. -/
theorem encodeSet_canonical (first second : List Nat)
    (hf : first.Pairwise (· < ·)) (hs : second.Pairwise (· < ·))
    (same : ∀ x, x ∈ first ↔ x ∈ second) : encodeSet first = encodeSet second := by
  have heq : first = second :=
    Sorted.ext (· < ·) (fun a => Nat.lt_irrefl a) (fun _ _ _ => Nat.lt_trans) first second hf hs same
  rw [heq]

end Oak.Stdlib.Crdt.Codec

/-! ## Failure frames of the extracted decoders and encoders

Over the extraction of `stdlib/crdt_codec.oak` (`CrdtExtracted.lean`). Each
decoder runs its scan, a function of the source bytes alone that returns no
storage, then the shape and capacity checks, and only then the fill; each
encoder runs the validity check and the size pass before the put. So a
call that reports an error returns its destination as it was given. The
statements hold for every input, valid or not, and every fuel. -/

namespace Oak.Stdlib.Crdt

/-- **A refused word-vector decode writes nothing** (the G-Counter, the
PN-Counter and the bounded counter decode through it). -/
theorem words_decode_failure_frame (state out : Array UInt64) (src : Array UInt8) (tag : UInt32)
    (fuel : Nat) (e : Error) (h : words_decode state src tag fuel = some (.Err e, out)) :
    out = state := by
  unfold words_decode at h
  simp only [Option.bind_eq_bind] at h
  rcases Option.bind_eq_some_iff.mp h with ⟨scanned, _, h2⟩
  cases scanned with
  | Err e' => simp at h2; exact h2.2.symm
  | Ok n =>
    simp only at h2
    split at h2
    · simp at h2; exact h2.2.symm
    · cases hf : words_fill state src fuel with
      | none => simp [hf] at h2
      | some p => simp [hf] at h2

theorem gcounter_decode_failure_frame (state out : Array UInt64) (src : Array UInt8) (fuel : Nat)
    (e : Error) (h : gcounter_decode state src fuel = some (.Err e, out)) : out = state := by
  unfold gcounter_decode at h
  simp only [Option.bind_eq_bind] at h
  rcases Option.bind_eq_some_iff.mp h with ⟨p, hp, h2⟩
  obtain ⟨r, st⟩ := p
  simp at h2
  rw [← h2.2]
  exact words_decode_failure_frame state st src ENC_GCOUNTER fuel e (by rw [hp, h2.1])

theorem pncounter_decode_failure_frame (state out : Array UInt64) (src : Array UInt8) (fuel : Nat)
    (e : Error) (h : pncounter_decode state src fuel = some (.Err e, out)) : out = state := by
  unfold pncounter_decode at h
  simp only [Option.bind_eq_bind] at h
  rcases Option.bind_eq_some_iff.mp h with ⟨p, hp, h2⟩
  obtain ⟨r, st⟩ := p
  simp at h2
  rw [← h2.2]
  exact words_decode_failure_frame state st src ENC_PNCOUNTER fuel e (by rw [hp, h2.1])

theorem bcounter_decode_failure_frame (state out : Array UInt64) (src : Array UInt8) (fuel : Nat)
    (e : Error) (h : bcounter_decode state src fuel = some (.Err e, out)) : out = state := by
  unfold bcounter_decode at h
  simp only [Option.bind_eq_bind] at h
  rcases Option.bind_eq_some_iff.mp h with ⟨p, hp, h2⟩
  obtain ⟨r, st⟩ := p
  simp at h2
  rw [← h2.2]
  exact words_decode_failure_frame state st src ENC_BCOUNTER fuel e (by rw [hp, h2.1])

/-- **A refused `gset_decode` writes nothing.** -/
theorem gset_decode_failure_frame (items out : Array UInt64) (src : Array UInt8) (fuel : Nat)
    (e : Error) (h : gset_decode items src fuel = some (.Err e, out)) : out = items := by
  unfold gset_decode at h
  simp only [Option.bind_eq_bind] at h
  rcases Option.bind_eq_some_iff.mp h with ⟨scanned, _, h2⟩
  cases scanned with
  | Err e' => simp at h2; exact h2.2.symm
  | Ok count =>
    simp only at h2
    split at h2
    · simp at h2; exact h2.2.symm
    · cases hf : gset_fill items src count fuel with
      | none => simp [hf] at h2
      | some p => simp [hf] at h2

/-- **A refused `lwwset_decode` writes nothing.** -/
theorem lwwset_decode_failure_frame (items out : Array LwwElem) (src : Array UInt8) (fuel : Nat)
    (e : Error) (h : lwwset_decode items src fuel = some (.Err e, out)) : out = items := by
  unfold lwwset_decode at h
  simp only [Option.bind_eq_bind] at h
  rcases Option.bind_eq_some_iff.mp h with ⟨scanned, _, h2⟩
  cases scanned with
  | Err e' => simp at h2; exact h2.2.symm
  | Ok count =>
    simp only at h2
    split at h2
    · simp at h2; exact h2.2.symm
    · cases hf : lwwset_fill items src count fuel with
      | none => simp [hf] at h2
      | some p => simp [hf] at h2

/-- **A refused `dots_decode` leaves the entries, the vector and the cloud
unchanged.** -/
theorem dots_decode_failure_frame (entries out : Array Dotted) (vv cloud out_vv out_cloud : Array UInt64)
    (src : Array UInt8) (fuel : Nat) (e : Error)
    (h : dots_decode entries vv cloud src fuel = some (.Err e, out, out_vv, out_cloud)) :
    out = entries ∧ out_vv = vv ∧ out_cloud = cloud := by
  unfold dots_decode at h
  simp only [Option.bind_eq_bind] at h
  rcases Option.bind_eq_some_iff.mp h with ⟨scanned, _, h2⟩
  cases scanned with
  | Err e' => simp at h2; exact ⟨h2.2.1.symm, h2.2.2.1.symm, h2.2.2.2.symm⟩
  | Ok head =>
    simp only at h2
    split at h2
    · simp at h2; exact ⟨h2.2.1.symm, h2.2.2.1.symm, h2.2.2.2.symm⟩
    · split at h2
      · simp at h2; exact ⟨h2.2.1.symm, h2.2.2.1.symm, h2.2.2.2.symm⟩
      · cases hf : dots_fill entries vv cloud src head fuel with
        | none => simp [hf] at h2
        | some p => simp [hf] at h2

/-- **A refused `seq_decode` leaves the nodes and the vector unchanged.** -/
theorem seq_decode_failure_frame (nodes out : Array SeqNode) (vv out_vv : Array UInt64)
    (src : Array UInt8) (fuel : Nat) (e : Error)
    (h : seq_decode nodes vv src fuel = some (.Err e, out, out_vv)) :
    out = nodes ∧ out_vv = vv := by
  unfold seq_decode at h
  simp only [Option.bind_eq_bind] at h
  rcases Option.bind_eq_some_iff.mp h with ⟨scanned, _, h2⟩
  cases scanned with
  | Err e' => simp at h2; exact ⟨h2.2.1.symm, h2.2.2.symm⟩
  | Ok head =>
    simp only at h2
    split at h2
    · simp at h2; exact ⟨h2.2.1.symm, h2.2.2.symm⟩
    · split at h2
      · simp at h2; exact ⟨h2.2.1.symm, h2.2.2.symm⟩
      · cases hf : seq_fill nodes vv src head fuel with
        | none => simp [hf] at h2
        | some p => simp [hf] at h2

/-- **A refused word-vector encode writes nothing**, and its only error is
`Full`. -/
theorem words_encode_failure_frame (dst out : Array UInt8) (tag : UInt32) (state : Array UInt64)
    (fuel : Nat) (e : Error) (h : words_encode dst tag state fuel = some (.Err e, out)) :
    out = dst ∧ e = .Full := by
  unfold words_encode at h
  simp only [Option.bind_eq_bind] at h
  rcases Option.bind_eq_some_iff.mp h with ⟨size, _, h2⟩
  split at h2
  · simp at h2; exact ⟨h2.2.symm, h2.1.symm⟩
  · cases hp : words_put dst tag state fuel with
    | none => simp [hp] at h2
    | some p => simp [hp] at h2

/-- **A refused `gset_encode` writes nothing**: the state is not valid, or
the buffer is too short. -/
theorem gset_encode_failure_frame (dst out : Array UInt8) (items : Array UInt64) (fuel : Nat)
    (e : Error) (h : gset_encode dst items fuel = some (.Err e, out)) :
    out = dst ∧ (e = .Invalid ∨ e = .Full) := by
  unfold gset_encode at h
  simp only [Option.bind_eq_bind] at h
  rcases Option.bind_eq_some_iff.mp h with ⟨valid, _, h2⟩
  split at h2
  · simp at h2; exact ⟨h2.2.symm, Or.inl h2.1.symm⟩
  · rcases Option.bind_eq_some_iff.mp h2 with ⟨p, hp, h3⟩
    rcases Option.bind_eq_some_iff.mp hp with ⟨size, _, h4⟩
    split at h4
    · simp at h4; subst h4; simp at h3; exact ⟨h3.2.symm, Or.inr h3.1.symm⟩
    · cases hput : gset_put dst items fuel with
      | none => simp [hput] at h4
      | some q => simp [hput] at h4; subst h4; simp at h3

/-- **A refused `lwwset_encode` writes nothing.** -/
theorem lwwset_encode_failure_frame (dst out : Array UInt8) (items : Array LwwElem) (fuel : Nat)
    (e : Error) (h : lwwset_encode dst items fuel = some (.Err e, out)) :
    out = dst ∧ (e = .Invalid ∨ e = .Full) := by
  unfold lwwset_encode at h
  simp only [Option.bind_eq_bind] at h
  rcases Option.bind_eq_some_iff.mp h with ⟨valid, _, h2⟩
  split at h2
  · simp at h2; exact ⟨h2.2.symm, Or.inl h2.1.symm⟩
  · rcases Option.bind_eq_some_iff.mp h2 with ⟨p, hp, h3⟩
    rcases Option.bind_eq_some_iff.mp hp with ⟨size, _, h4⟩
    split at h4
    · simp at h4; subst h4; simp at h3; exact ⟨h3.2.symm, Or.inr h3.1.symm⟩
    · cases hput : lwwset_put dst items fuel with
      | none => simp [hput] at h4
      | some q => simp [hput] at h4; subst h4; simp at h3

/-- **A refused `dots_encode` writes nothing.** -/
theorem dots_encode_failure_frame (dst out : Array UInt8) (entries : Array Dotted)
    (vv cloud : Array UInt64) (fuel : Nat) (e : Error)
    (h : dots_encode dst entries vv cloud fuel = some (.Err e, out)) :
    out = dst ∧ (e = .Invalid ∨ e = .Full) := by
  unfold dots_encode at h
  simp only [Option.bind_eq_bind] at h
  rcases Option.bind_eq_some_iff.mp h with ⟨valid, _, h2⟩
  split at h2
  · simp at h2; exact ⟨h2.2.symm, Or.inl h2.1.symm⟩
  · rcases Option.bind_eq_some_iff.mp h2 with ⟨p, hp, h3⟩
    rcases Option.bind_eq_some_iff.mp hp with ⟨size, _, h4⟩
    split at h4
    · simp at h4; subst h4; simp at h3; exact ⟨h3.2.symm, Or.inr h3.1.symm⟩
    · cases hput : dots_put dst entries vv cloud fuel with
      | none => simp [hput] at h4
      | some q => simp [hput] at h4; subst h4; simp at h3

/-- **A refused `seq_encode` writes nothing.** -/
theorem seq_encode_failure_frame (dst out : Array UInt8) (nodes : Array SeqNode)
    (vv : Array UInt64) (fuel : Nat) (e : Error)
    (h : seq_encode dst nodes vv fuel = some (.Err e, out)) :
    out = dst ∧ (e = .Invalid ∨ e = .Full) := by
  unfold seq_encode at h
  simp only [Option.bind_eq_bind] at h
  rcases Option.bind_eq_some_iff.mp h with ⟨valid, _, h2⟩
  split at h2
  · simp at h2; exact ⟨h2.2.symm, Or.inl h2.1.symm⟩
  · rcases Option.bind_eq_some_iff.mp h2 with ⟨p, hp, h3⟩
    rcases Option.bind_eq_some_iff.mp hp with ⟨size, _, h4⟩
    split at h4
    · simp at h4; subst h4; simp at h3; exact ⟨h3.2.symm, Or.inr h3.1.symm⟩
    · cases hput : seq_put dst nodes vv fuel with
      | none => simp [hput] at h4
      | some q => simp [hput] at h4; subst h4; simp at h3

end Oak.Stdlib.Crdt
