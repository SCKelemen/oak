import Std.Tactic.BVDecide
import Oak.Stdlib.NetExtracted

namespace Oak.Stdlib.Net

/-- An exact-size encode followed by a decode. A wrong count or error also
    fails the round trip. Both calls are the extracted public Oak operations. -/
def byteRoundTrip (ip : net__IP) (size fuel : Nat) : Option net__IP := do
  let (r, data) ← net__ip_uto_ubytes ip (Array.replicate size 0) fuel
  let .Ok n := r | none
  if n != size.toUInt32 then none else
    let .Ok address ← net__ip_ufrom_ubytes data fuel | none
    return address

local macro "reduce_byte_round_trip" : tactic => `(tactic|
  simp [byteRoundTrip, net__ip_uto_ubytes, net__ip_ufrom_ubytes, net__is_uipv4,
    net__is_uipv6, net__ip_uword, endian__write_uu32_ube, endian__read_uu32_ube,
    endian__endian_urange_ufits_uimpl, bind, Option.bind, pure, Pure.pure, Array.setIfInBounds, Array.getD])

theorem ipv4_bytes_round_trip (w : UInt32) (fuel : Nat) :
    byteRoundTrip ⟨4, 0, 0, 0, w⟩ 4 fuel = some ⟨4, 0, 0, 0, w⟩ := by
  reduce_byte_round_trip
  bv_decide

theorem ipv6_bytes_round_trip (a b c d : UInt32) (fuel : Nat) :
    byteRoundTrip ⟨6, a, b, c, d⟩ 16 fuel = some ⟨6, a, b, c, d⟩ := by
  reduce_byte_round_trip
  bv_decide

/-- The four octets of a big-endian address word, most significant first. -/
def networkOctets (w : UInt32) : Array UInt8 :=
  #[(w >>> 24).toUInt8, (w >>> 16).toUInt8, (w >>> 8).toUInt8, w.toUInt8]

theorem ipv4_network_order (w : UInt32) (fuel : Nat) :
    net__ip_uto_ubytes ⟨4, 0, 0, 0, w⟩ (Array.replicate 4 0) fuel =
      some (.Ok 4, networkOctets w) := by
  simp [net__ip_uto_ubytes, net__is_uipv4, endian__write_uu32_ube, endian__endian_urange_ufits_uimpl,
    networkOctets, Array.setIfInBounds, bind, Option.bind, pure, Pure.pure]
  rfl

theorem ipv6_network_order (a b c d : UInt32) (fuel : Nat) :
    net__ip_uto_ubytes ⟨6, a, b, c, d⟩ (Array.replicate 16 0) fuel =
      some (.Ok 16, networkOctets a ++ networkOctets b ++ networkOctets c ++ networkOctets d) := by
  simp [net__ip_uto_ubytes, net__is_uipv4, net__is_uipv6, endian__write_uu32_ube,
    endian__endian_urange_ufits_uimpl, networkOctets, Array.setIfInBounds, bind, Option.bind, pure, Pure.pure]
  rfl

theorem ip_bytes_reject_wrong_size (src : Array UInt8) (fuel : Nat)
    (h4 : src.size.toUInt32 ≠ 4) (h16 : src.size.toUInt32 ≠ 16) :
    net__ip_ufrom_ubytes src fuel = some (.Err .InvalidArgument) := by
  simp [net__ip_ufrom_ubytes, h4, h16]

theorem ip_bytes_short_preserves_destination (ip : net__IP) (dst : Array UInt8) (fuel : Nat)
    (short : (ip.version = 4 ∧ dst.size.toUInt32 < 4) ∨ (ip.version = 6 ∧ dst.size.toUInt32 < 16)) :
    net__ip_uto_ubytes ip dst fuel = some (.Err .ResourceExhausted, dst) := by
  rcases short with ⟨h, small⟩ | ⟨h, small⟩ <;>
    simp [net__ip_uto_ubytes, net__is_uipv4, net__is_uipv6, h, small, bind, Option.bind]

end Oak.Stdlib.Net
