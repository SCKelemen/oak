import Std.Tactic.BVDecide
import Oak.Stdlib.NetExtracted
import Oak.Stdlib.PathGlobLaws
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
  cases found <;> simp_all [net__join_uhost_uport, net__join_uparts, bind, Option.bind]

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

end Oak.Stdlib.Net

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
