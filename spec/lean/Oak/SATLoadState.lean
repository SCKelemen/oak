import Oak.SATWatchLoadState
import Oak.SATWatchWorld

/-! Combined live database, initialized assignments and bump frontier during
formula loading, before preprocessing or search modifies the row cursors. -/
namespace Oak.SATPropagation.WatchLoad

structure LoaderState (l : SatLayout) (m : Array UInt32) : Prop where
  world : WatchReachability.World l m
  layout : WatchLoad.Layout l m
  packed : PackedTo l m (used l m).toNat
  usedBound : (used l m).toNat ≤ l.store_cap.toNat
  codes : ∀ v : Nat, v < l.vars.toNat → (get l m .assign v).toNat ≤ 2
  reset : ∀ c : UInt32, c.toNat < ActiveDB.count l m → 2 ≤ ActiveDB.width l m c →
    get l m .cursors c.toNat = 2

end Oak.SATPropagation.WatchLoad
