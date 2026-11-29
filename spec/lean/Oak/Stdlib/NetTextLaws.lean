import Oak.Stdlib.NetExtracted
import Oak.Stdlib.PathExtracted
import Oak.Stdlib.UrlExtracted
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
