import Std.Tactic.BVDecide
import Oak.Stdlib.NetAddressByteLaws
import Oak.Stdlib.PathGlobLaws
import Oak.Stdlib.PathNameLaws
import Oak.Stdlib.UrlIPLiteralLaws
import Oak.Stdlib.RegexRangeExtracted

namespace Oak.Stdlib.Net

theorem invalid_port_preserves_destination (host dst : Array UInt8) (port : UInt32)
    (fuel : Nat) (h : 65535 < port) :
    net__join_uport host port dst fuel = some (.Err .InvalidArgument, dst) := by
  simp [net__join_uport, h]

/-- The colon scan decides the exact wire overhead. Rejection precedes every write. -/
theorem insufficient_capacity_preserves_destination (host port dst : Array UInt8)
    (fuel : Nat) (found : Option_u32) (scan : bytes__find host 58 fuel = some found)
    (short : host.size.toUInt32.toUInt64 + port.size.toUInt32.toUInt64 +
      (match found with | .Some _ => (3 : UInt64) | .None => 1) > dst.size.toUInt32.toUInt64) :
    net__join_uhost_uport host port dst fuel = some (.Err .ResourceExhausted, dst) := by
  cases found <;> simp_all [net__join_uhost_uport, net__join_uparts, net__write_uhost_uport, bind, Option.bind]

/-- A scoped IPv6 endpoint includes the brackets, percent sign and port separator. -/
theorem scoped_endpoint_short_preserves_destination (host port zone dst : Array UInt8) (fuel : Nat)
    (z : zone.size.toUInt32 ≠ 0)
    (short : host.size.toUInt32.toUInt64 + port.size.toUInt32.toUInt64 + 3 +
      (1 + zone.size.toUInt32.toUInt64) > dst.size.toUInt32.toUInt64) :
    net__write_uhost_uport host port true zone dst fuel = some (.Err .ResourceExhausted, dst) := by
  simp [net__write_uhost_uport, z, short]

/-- Compare the extracted formatter with Lean's decimal spelling and feed the
    exact written bytes into the extracted socket port parser. -/
def portDecimalRoundTrip (p : UInt16) : Bool := Id.run do
  let some (start, digits) := net__port_udigits p (Array.replicate 5 0) 6 | return false
  let text := digits.extract start.toNat 5
  return text == (toString p.toNat).toUTF8.data &&
    net__decimal_uport text 6 == some (.Ok p)

theorem port_decimal_round_trip (p : UInt16) : portDecimalRoundTrip p = true := by
  have allPorts : (List.range 65536).all (fun n => portDecimalRoundTrip n.toUInt16) = true := by
    native_decide
  have h := List.all_eq_true.mp allPorts p.toNat (List.mem_range.mpr p.toNat_lt)
  simpa using h

example : net__join_uport #[58,58,49] 65535 (Array.replicate 12 255) 16 =
    some (.Ok 11, #[91,58,58,49,93,58,54,53,53,51,53,255]) := by decide

/-- Every IPv4 word, including its IPv4-mapped IPv6 spelling, is classified
against the inclusive network endpoints. Only native 0.0.0.0 is unspecified. -/
theorem ipv4_scope_ranges (w : UInt32) (mapped : Bool) (fuel : Nat) :
    let ip : net__IP := if mapped then ⟨6, 0, 0, 65535, w⟩ else ⟨4, 0, 0, 0, w⟩
    net__is_uloopback ip fuel = some (decide (0x7f000000 ≤ w ∧ w ≤ 0x7fffffff)) ∧
    net__is_uprivate ip fuel = some (decide ((0x0a000000 ≤ w ∧ w ≤ 0x0affffff) ∨
      (0xac100000 ≤ w ∧ w ≤ 0xac1fffff) ∨ (0xc0a80000 ≤ w ∧ w ≤ 0xc0a8ffff))) ∧
    net__is_ulink_ulocal_uunicast ip fuel = some (decide (0xa9fe0000 ≤ w ∧ w ≤ 0xa9feffff)) ∧
    net__is_ulink_ulocal_umulticast ip fuel = some (decide (0xe0000000 ≤ w ∧ w ≤ 0xe00000ff)) ∧
    net__is_uinterface_ulocal_umulticast ip fuel = some false ∧
    net__is_uunspecified ip fuel = some (!mapped && (w == 0)) := by
  cases mapped <;> simp [net__is_uloopback, net__is_uprivate, net__is_ulink_ulocal_uunicast,
    net__is_ulink_ulocal_umulticast, net__is_uinterface_ulocal_umulticast, net__is_uunspecified,
    net__has_uipv4_ubits, net__is_uipv4, net__is_uipv6] <;> bv_decide

/-- Native IPv6 prefix and multicast scope checks, independent of the flag
nibble and of the unused host bits. -/
theorem ipv6_scope_ranges (a b c d : UInt32) (fuel : Nat)
    (native : ¬(a = 0 ∧ b = 0 ∧ c = 65535)) :
    let ip : net__IP := ⟨6, a, b, c, d⟩
    net__is_uloopback ip fuel = some (decide (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 1)) ∧
    net__is_uprivate ip fuel = some (decide (0xfc000000 ≤ a ∧ a ≤ 0xfdffffff)) ∧
    net__is_ulink_ulocal_uunicast ip fuel = some (decide (0xfe800000 ≤ a ∧ a ≤ 0xfebfffff)) ∧
    net__is_ulink_ulocal_umulticast ip fuel = some (decide (0xff000000 ≤ a ∧ ((a >>> 16) &&& 15) = 2)) ∧
    net__is_uinterface_ulocal_umulticast ip fuel = some (decide (0xff000000 ≤ a ∧ ((a >>> 16) &&& 15) = 1)) ∧
    net__is_uunspecified ip fuel = some (decide (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0)) := by
  have noMap : net__has_uipv4_ubits ⟨6, a, b, c, d⟩ fuel = some false := by
    simp [net__has_uipv4_ubits, net__is_uipv4, net__is_uipv6]
    bv_decide
  simp [net__is_uloopback, net__is_uprivate, net__is_ulink_ulocal_uunicast,
    net__is_ulink_ulocal_umulticast, net__is_uinterface_ulocal_umulticast, net__is_uunspecified,
    noMap, net__is_uipv4, net__is_uipv6] <;> bv_decide

/-- Compare only the high bits of a word, using right shifts to discard
    host bits. The word starts at offset 0, 32, 64 or 96 in the address. -/
def highBitsAgree (x y bits offset : UInt32) : Bool :=
  if bits ≤ offset then true else if offset + 32 ≤ bits then x == y
  else (x >>> (offset + 32 - bits)) == (y >>> (offset + 32 - bits))

private theorem prefix_word_agrees (x y bits offset : UInt32) (fuel : Nat) :
    (net__prefix_uword (x ^^^ y) bits offset fuel).map (· == 0) =
      some (highBitsAgree x y bits offset) := by
  simp [net__prefix_uword, highBitsAgree, pure, Pure.pure] <;> bv_decide

theorem ipv4_prefix_membership (x y bits : UInt32) (fuel : Nat) :
    net__prefix_ucontains ⟨⟨4, 0, 0, 0, x⟩, bits⟩ ⟨4, 0, 0, 0, y⟩ fuel =
      some (highBitsAgree x y bits 0) := by
  simpa [net__prefix_ucontains, net__is_uipv4, net__prefix_uword, bind, Option.bind,
    pure, Pure.pure] using prefix_word_agrees x y bits 0 fuel

theorem ipv6_prefix_membership (a b c d w x y z bits : UInt32) (fuel : Nat) :
    net__prefix_ucontains ⟨⟨6, a, b, c, d⟩, bits⟩ ⟨6, w, x, y, z⟩ fuel =
      some (highBitsAgree a w bits 0 && highBitsAgree b x bits 32 &&
        highBitsAgree c y bits 64 && highBitsAgree d z bits 96) := by
  have h0 := prefix_word_agrees a w bits 0 fuel
  have h32 := prefix_word_agrees b x bits 32 fuel
  have h64 := prefix_word_agrees c y bits 64 fuel
  have h96 := prefix_word_agrees d z bits 96 fuel
  simp [net__prefix_uword, pure, Pure.pure] at h0 h32 h64 h96
  simp [net__prefix_ucontains, net__is_uipv4, net__is_uipv6, net__prefix_uword,
    bind, Option.bind, pure, Pure.pure, h0, h32, h64, h96]

theorem prefix_other_family (p : net__Prefix) (ip : net__IP) (fuel : Nat)
    (h : p.address.version ≠ ip.version) :
    net__prefix_ucontains p ip fuel = some false := by
  simp [net__prefix_ucontains, h]

private def wordMask (bits offset : UInt32) : UInt32 :=
  if bits ≤ offset then 0 else if offset + 32 ≤ bits then 0xffffffff
  else 0xffffffff <<< (offset + 32 - bits)

private theorem prefix_word_mask (word bits offset : UInt32) (fuel : Nat) :
    net__prefix_uword word bits offset fuel = some (word &&& wordMask bits offset) := by
  simp [net__prefix_uword, wordMask, pure, Pure.pure]
  bv_decide

theorem prefix_masked_idempotent (p : net__Prefix) (fuel : Nat) :
    (net__prefix_umasked p fuel >>= fun m => net__prefix_umasked m fuel) =
      net__prefix_umasked p fuel := by
  simp [net__prefix_umasked, net__is_uipv4, prefix_word_mask, bind, Option.bind,
    pure, Pure.pure, UInt32.and_assoc]

private theorem prefix_equal_width_symmetric (x y : net__IP) (bits : UInt32) (fuel : Nat) :
    net__prefix_ucontains ⟨x, bits⟩ y fuel = net__prefix_ucontains ⟨y, bits⟩ x fuel := by
  by_cases h : x.version = y.version
  · simp [net__prefix_ucontains, net__is_uipv4, net__is_uipv6, h, UInt32.xor_comm]
  · simp [net__prefix_ucontains, h, Ne.symm h]

theorem prefix_overlaps_symmetric (a b : net__Prefix) (fuel : Nat) :
    net__prefix_uoverlaps a b fuel = net__prefix_uoverlaps b a fuel := by
  rcases a with ⟨x, m⟩
  rcases b with ⟨y, n⟩
  by_cases h : m ≤ n
  · by_cases k : n ≤ m
    · have eq : m = n := by bv_decide
      subst n
      simp [net__prefix_uoverlaps, prefix_equal_width_symmetric x y]
    · simp [net__prefix_uoverlaps, h, k]
  · have k : n ≤ m := by bv_decide
    simp [net__prefix_uoverlaps, h, k]

end Oak.Stdlib.Net

namespace Oak.Stdlib.UDPBatch

/-- With at most 32 slots, the native capacity check computes the exact footprint. -/
theorem footprint_exact (width count : UInt32) (bounded : count.toNat ≤ 32) :
    (width.toUInt64 * count.toUInt64).toNat = width.toNat * count.toNat := by
  have hw := width.toNat_lt
  have h := Nat.mul_le_mul (Nat.le_of_lt hw) bounded
  simp only [UInt64.toNat_mul, UInt32.toNat_toUInt64]
  exact Nat.mod_eq_of_lt (by omega)

theorem slot_end_le (i count width used capacity : Nat) (slot : i < count)
    (size : used ≤ width) (space : count * width ≤ capacity) :
    i * width + used ≤ capacity := by
  calc
    i * width + used ≤ i * width + width := Nat.add_le_add_left size _
    _ = (i + 1) * width := (Nat.succ_mul i width).symm
    _ ≤ count * width := Nat.mul_le_mul_right width slot
    _ ≤ capacity := space

theorem retry_footprint (done count width capacity : Nat) (prefix_done : done ≤ count)
    (fits : count * width ≤ capacity) : (count - done) * width ≤ capacity - done * width := by
  have h : (count - done) * width + done * width = count * width := by
    rw [← Nat.add_mul, Nat.sub_add_cancel prefix_done]
  omega

end Oak.Stdlib.UDPBatch

namespace Oak.Stdlib.Path

theorem split_adjacent (src : Array UInt8) (fuel : Nat) (parts : PathSplit)
    (ok : path_split src fuel = some parts) :
    parts.dir.start = 0 ∧ parts.dir.end_ = parts.file.start ∧ parts.file.end_ = src.size.toUInt32 := by
  cases hs : path_last_slash src src.size.toUInt32 fuel with
  | none => simp [path_split, hs, bind, Option.bind] at ok
  | some last =>
    simp [path_split, path_range, hs, bind, Option.bind, pure, Pure.pure] at ok
    subst parts
    exact ⟨rfl, rfl, rfl⟩

example : path_match_glob "src/**/*.oak".toUTF8.data "src/net/http.oak".toUTF8.data 64 =
    some (.Ok true) := by decide
example : path_match_glob "src/*.oak".toUTF8.data "src/net/http.oak".toUTF8.data 64 =
    some (.Ok false) := by decide
example : path_match_glob #[91] #[120] 16 = some (.Err .BadPattern) := by decide

example : path_match_glob "missing/[".toUTF8.data "other/x".toUTF8.data 32 =
    some (.Err .BadPattern) := by decide

end Oak.Stdlib.Path

namespace Oak.Stdlib.Url

theorem port_in_range (src : Array UInt8) (parsed : Url) (fuel : Nat) (port : UInt32)
    (ok : url_port_number src parsed fuel = some (.Some port)) : port ≤ 65535 := by
  unfold url_port_number at ok
  split at ok
  · simp [pure, Pure.pure] at ok
  · cases hs : url_port_number.loop1 src parsed 0 parsed.port.start fuel with
    | none => simp [hs, bind, Option.bind] at ok
    | some p =>
      rcases p with ⟨value, i⟩
      by_cases h : value ≤ 65535 <;> simp [hs, h, bind, Option.bind, pure, Pure.pure] at ok
      simpa [← ok] using h

end Oak.Stdlib.Url

namespace Oak.Stdlib.RegexRange

theorem find_range_contract (start stop size : UInt32) (fuel : Nat) :
    regex__checked_urange start stop size fuel =
      some (if start ≤ stop ∧ stop ≤ size then .Ok (.Found ⟨start, stop⟩) else .Err .InvalidRange) := by
  by_cases h : start ≤ stop <;> by_cases k : stop ≤ size <;> simp [regex__checked_urange, h, k]

end Oak.Stdlib.RegexRange

namespace Oak.Stdlib

/-- A capacity check for two Oak spans and one separator agrees with natural
number addition even when their combined size exceeds the u32 address space. -/
private theorem combined_short_iff (capacity a b : UInt32) :
    capacity.toUInt64 < a.toUInt64 + 1 + b.toUInt64 ↔
      capacity.toNat < a.toNat + 1 + b.toNat := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  rw [UInt64.lt_iff_toNat_lt]
  simp only [UInt64.toNat_add, UInt32.toNat_toUInt64, UInt64.reduceToNat]
  rw [Nat.mod_eq_of_lt (show a.toNat + 1 < 2^64 by omega), Nat.mod_eq_of_lt (by omega)]

theorem Path.join_short_preserves_destination (dst a b : Array UInt8) (fuel : Nat)
    (nonempty : a.size.toUInt32 ≠ 0 ∨ b.size.toUInt32 ≠ 0)
    (short : dst.size.toUInt32.toNat < a.size.toUInt32.toNat + 1 + b.size.toUInt32.toNat) :
    Path.path_join dst a b fuel = some (.Err .DestinationTooSmall, dst) := by
  have h := (combined_short_iff _ _ _).mpr short
  rcases nonempty with ha | hb <;> simp_all [Path.path_join]

theorem Url.resolve_short_preserves_destination (dst base ref : Array UInt8) (fuel : Nat)
    (short : dst.size.toUInt32.toNat < base.size.toUInt32.toNat + 1 + ref.size.toUInt32.toNat) :
    Url.url_resolve dst base ref fuel = some (.Err .DestinationTooSmall, dst) := by
  have h := (combined_short_iff _ _ _).mpr short
  simp [Url.url_resolve, h]

end Oak.Stdlib
