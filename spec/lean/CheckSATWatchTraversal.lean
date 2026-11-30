import Oak.SATWatchTotality
import Oak.SATSignedFixture
import Lean

open Oak Oak.SATPropagation Oak.SATPropagation.WatchSearch.Relocation Oak.SATPropagation.WatchReachability
open Oak.SATPropagation.WatchVisit.Semantics Oak.SATPropagation.WatchTraversal Oak.SATEnqueue

namespace WatchTraversalChecks

set_option maxRecDepth 8192

private def l : SatLayout :=
  { (default : SatLayout) with
    vars := 6, clause_cap := 4, store_cap := 9,
    level_at := 6, reason_at := 12, trail_at := 18, starts_at := 24, lengths_at := 28, store_at := 32,
    watch_head_at := 41, watch_next_at := 55, watch_block_at := 63, learnt_at := 71, literal_state_at := 71, remap_at := 83, state_at := 87 }

-- Build the four active clauses [0,8], [0,4,6], [0,10], [0,2].
-- The alternate replaces 8 with 11, the negation of the previously forced 10.
-- Initial trail [1,2] makes 0 false and 2 true.
private def raw (alt : Bool) : Array UInt32 :=
  SignedLookup.fixture l <| #[2,1,0,0,0,0,0,0,0,0,0,0,
    SAT_NONE,SAT_NONE,0,0,0,0,1,2,0,0,0,0,
    0,2,5,7,2,3,2,2,0,if alt then 11 else 8,0,4,
    6,0,10,0,2,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,4,0,0,2] ++ Array.replicate 41 0

private def arena (alt : Bool) := ((sat_rebuild_watches_pass l (raw alt) 4 32).getD ((),#[])).2

private theorem layout (alt : Bool) : ActiveDB.Layout l (raw alt) := by
  cases alt <;> constructor
  all_goals first | (refine ⟨?_,by decide,by decide,by decide,?_⟩ <;> constructor <;> decide +kernel) | decide +kernel

private structure SmallRows (m : Array UInt32) : Prop where
  count : ActiveDB.count l m = 4
  store : ∀ c : Fin 4, ActiveDB.start l m c.val.toUInt32 + ActiveDB.width l m c.val.toUInt32 ≤ l.store_cap.toNat
  disjoint : ∀ c d : Fin 4, c ≠ d →
    ActiveDB.start l m c.val.toUInt32 + ActiveDB.width l m c.val.toUInt32 ≤ ActiveDB.start l m d.val.toUInt32 ∨
    ActiveDB.start l m d.val.toUInt32 + ActiveDB.width l m d.val.toUInt32 ≤ ActiveDB.start l m c.val.toUInt32
  width : ∀ c : Fin 4, ActiveDB.width l m c.val.toUInt32 ≤ 3
  words : ∀ c : Fin 4, ∀ i : Fin 3, i.val < ActiveDB.width l m c.val.toUInt32 →
    varIndex (word l m c.val.toUInt32 i.val) < l.vars.toNat ∧ (value l m (varIndex (word l m c.val.toUInt32 i.val))).toNat ≤ 2

private theorem small {m} (h : SmallRows m) : Rows l m := by
  have narrow (c : UInt32) (hc : c.toNat < ActiveDB.count l m) : ∃ i : Fin 4, i.val.toUInt32 = c :=
    ⟨⟨c.toNat,h.count ▸ hc⟩,UInt32.ofNat_toNat⟩
  refine ⟨⟨by rw [h.count]; decide,?_,?_⟩,?_,?_⟩
  · intro c hc; obtain ⟨i,rfl⟩ := narrow c hc; exact h.store i
  · intro c d hc hd ne; obtain ⟨i,rfl⟩ := narrow c hc; obtain ⟨j,rfl⟩ := narrow d hd
    exact h.disjoint i j (fun eq => ne (eq ▸ rfl))
  all_goals
    intro c hc n hn
    obtain ⟨i,rfl⟩ := narrow c hc
    have bound := h.width i
    have checked := h.words i ⟨n,by omega⟩ hn
    first | exact checked.1 | exact checked.2

private theorem rows (alt : Bool) : Rows l (raw alt) := by
  apply small
  constructor <;> cases alt <;> decide +kernel

private theorem world (alt : Bool) : World l (arena alt) := by
  obtain ⟨out,run,frame,installed⟩ := (rows alt).rebuilt (layout alt) (kept:=4) (fuel:=32)
    (by cases alt <;> decide +kernel) (by decide) (by decide)
  have eq : arena alt = out := by simp only [arena,run,Option.getD_some]
  refine ⟨(layout alt).of_size (eq ▸ frame.size),?_,?_,eq ▸ installed, SignedLookup.of_checks (by cases alt <;> decide +kernel)⟩
  · constructor <;> cases alt <;> decide +kernel
  · have words : trail l (arena alt) = [1,2] := by cases alt <;> decide +kernel
    constructor
    · cases alt <;> decide +kernel
    all_goals intro x hx; rw [words] at hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    all_goals rcases hx with rfl | rfl <;> cases alt <;> decide +kernel

private def result (alt : Bool) := (sat_propagate l (arena alt) 32).getD (SAT_NONE,#[])
private theorem replay (alt : Bool) : sat_propagate l (arena alt) 32 = some (result alt) := by cases alt <;> decide +kernel

-- A real hit and a unit form the dynamically satisfied prefix of a move.
-- The last watch then enqueues another word, and both new words are dequeued.
example : (result false).1 = SAT_NONE ∧ Queue.word l (result false).2 ST_WATCH_VISITS = 4 ∧
    Queue.word l (result false).2 ST_BLOCK_HITS = 1 ∧ Queue.word l (result false).2 ST_QHEAD = 4 ∧
    trail l (result false).2 = [1,2,10,8] ∧ (Pointer.head 6).read l (result false).2 = 2 := by decide +kernel
example : World l (result false).2 ∧
    ∀ a, ActiveDB.Completes l (result false).2 a ↔ ActiveDB.Completes l (arena false) a := by
  obtain ⟨state,_,same,_⟩ := propagate (world false) (replay false)
  exact ⟨state,same⟩

-- In the alternate the same mutating prefix reaches a false active row.
-- The public call returns clause zero and stops with two trail words pending.
example : (result true).1 = 0 ∧ Queue.word l (result true).2 ST_QHEAD = 1 ∧
    trail l (result true).2 = [1,2,10] ∧ Queue.word l (result true).2 ST_WATCH_VISITS = 4 := by decide +kernel
example : 0 < ActiveDB.count l (result true).2 ∧
    ∀ a, Extends l (result true).2 a → ¬ RupCheck.SatisfiesClause a (clauseAt l (result true).2 0) :=
  (propagate (world true) (replay true)).2.2.2 (by decide +kernel)
example : ¬ ∃ a, ActiveDB.Completes l (arena true) a :=
  unsatisfiable_of_conflict (world true) (replay true) (by decide +kernel)

-- Both mixed-visit paths run out of fuel at five and finish at six.
-- The uniform layout bound also returns the same complete physical arena.
example (alt : Bool) : sat_propagate l (arena alt) 5 = none ∧
    sat_propagate l (arena alt) 6 = some (result alt) ∧
    WatchTotality.fuelBound l (Queue.initial l (arena alt)).head = 24 ∧
    sat_propagate l (arena alt) 24 = some (result alt) := by cases alt <;> decide +kernel

example (alt : Bool) {fuel : Nat} (enough : 24 ≤ fuel) :
    ∃ c m, sat_propagate l (arena alt) fuel = some (c,m) := by
  apply WatchTotality.propagate (world alt)
  have bound : WatchTotality.fuelBound l (Queue.initial l (arena alt)).head = 24 := by cases alt <;> decide +kernel
  rwa [bound]

run_cmd do
  for n in [``hits_enqueue,``hits_move,``list_run,``watchList,``queue,``run_before_publish,``publish,``propagate,``unsatisfiable_of_conflict,``drains,
      ``list_total,``WatchTotality.bucket_length,``WatchTotality.watch_list,``WatchTotality.propagate] do
    for ax in ← Lean.collectAxioms n do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{n} depends on nonstandard axiom {ax}"

end WatchTraversalChecks
