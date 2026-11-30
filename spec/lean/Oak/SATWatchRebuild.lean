import Oak.SATWatchInstallLists

/-! The final two loops of the production clause-deletion routine clear all
literal heads and then install both watches of each surviving wide clause. -/
namespace Oak.SATPropagation.WatchRebuild

open Oak WatchSearch

abbrev headCount (l : SatLayout) := 2 * (l.vars.toNat + 1)
abbrev lengthWord (l : SatLayout) (m : Array UInt32) (c : UInt32) :=
  m.getD (l.lengths_at + c).toNat 0
abbrev word (l : SatLayout) (m : Array UInt32) (c k : UInt32) :=
  literal l m (m.getD (l.starts_at + c).toNat 0) k

private theorem increment {i limit : UInt32} (h : i < limit) : (i+1).toNat = i.toNat+1 := by
  have hi : i.toNat < limit.toNat := h
  exact Backtrack.addAddr i 1 (by change i.toNat+1 < 2^32; have := limit.toNat_lt; omega)

private theorem clearFrom {l : SatLayout} {m : Array UInt32} {total i : UInt32} {fuel : Nat}
    (room : l.watch_head_at.toNat+total.toNat ≤ m.size)
    (top : l.watch_head_at.toNat+total.toNat ≤ 2^32)
    (index : i ≤ total) (enough : total.toNat-i.toNat < fuel) :
    ∃ out, sat_rebuild_watches_pass.loop1 l m total i fuel = some (out,total) ∧
      out.size = m.size ∧ ∀ q, out.getD q 0 =
        if l.watch_head_at.toNat + i.toNat ≤ q ∧ q < l.watch_head_at.toNat+total.toNat then SAT_NONE
        else m.getD q 0 := by
  induction fuel generalizing m i with
  | zero => omega
  | succ f ih =>
    rw [sat_rebuild_watches_pass.loop1]
    by_cases more : i < total
    · simp only [more,decide_true,if_true]
      have hi : i.toNat < total.toNat := more
      have next := increment more
      have addr := Backtrack.addAddr l.watch_head_at i (by omega)
      let mid := m.setIfInBounds (l.watch_head_at+i).toNat SAT_NONE
      have sz : mid.size = m.size := by simp [mid]
      obtain ⟨out,ran,szOut,reads⟩ := ih (m := mid) (i := i+1) (sz ▸ room)
        (UInt32.le_iff_toNat_le.mpr (by omega)) (by omega)
      refine ⟨out,ran,szOut.trans sz,fun q => ?_⟩
      rw [reads,next]
      dsimp only [mid]
      rw [addr,Backtrack.readWrite _ _ _ _ (by omega)]
      split <;> split <;> simp_all <;> omega
    · have eq := UInt32.le_antisymm index (UInt32.not_lt.mp more)
      subst i
      exact ⟨m,by simp, rfl,fun q => by rw [if_neg (by omega)]⟩

/-- The physical writes leave the input words before the watch table and the
published state block unchanged. They also preserve the interval between the
blocker and cursor tables, including both signs of every cached variable. -/
structure Frame (l : SatLayout) (m out : Array UInt32) : Prop where
  size : out.size = m.size
  read : ∀ q, q < l.watch_head_at.toNat ∨ l.state_at.toNat ≤ q → out.getD q 0 = m.getD q 0
  gap : ∀ q, l.watch_block_at.toNat+2*l.clause_cap.toNat ≤ q → q<l.remap_at.toNat →
    out.getD q 0=m.getD q 0

theorem Frame.refl (l : SatLayout) (m : Array UInt32) : Frame l m m := ⟨rfl,fun _ _ => rfl,fun _ _ _ => rfl⟩

theorem Frame.trans {l a b c} (ab : Frame l a b) (bc : Frame l b c) : Frame l a c :=
  ⟨bc.size.trans ab.size, fun q h => (bc.read q h).trans (ab.read q h),
    fun q lo hi => (bc.gap q lo hi).trans (ab.gap q lo hi)⟩

theorem Frame.headers {l m out} (fr : Frame l m out) (layout : ActiveDB.Layout l m)
    (db : ActiveDB.RepresentedDB l m) : ActiveDB.Headers l m out := by
  have cap := db.bounded
  have starts := layout.starts
  have lengths := layout.lengths
  have store := layout.regions.store
  refine ⟨?_,fun c live => congrArg UInt32.toNat (fr.read _ (.inl (by omega))),
    fun c live => congrArg UInt32.toNat (fr.read _ (.inl (by omega)))⟩
  simp only [ActiveDB.count,Queue.word,ST_CLAUSES,UInt32.add_zero, fr.read _ (.inr (Nat.le_refl _))]

theorem clear {l m fuel} (layout : ActiveDB.Layout l m) (enough : headCount l < fuel) :
    ∃ out, sat_rebuild_watches_pass.loop1 l m (2*(l.vars+1)) 0 fuel = some (out,2*(l.vars+1)) ∧
      Frame l m out ∧ ∀ f : UInt32, f.toNat < headCount l →
        out.getD (l.watch_head_at.toNat+f.toNat) 0 = SAT_NONE := by
  have heads := layout.regions.heads
  have links := layout.regions.links
  have blocks := layout.regions.blocks
  have room := layout.regions.allocated
  have scratch := layout.scratch
  have state := layout.state
  have bound := l.watch_next_at.toNat_lt
  have count : ((2:UInt32)*(l.vars+1)).toNat = headCount l := by
    simp (disch := omega) only [UInt32.toNat_add, UInt32.toNat_mul, UInt32.toNat_one,
      show (2:UInt32).toNat = 2 by rfl, Nat.mod_eq_of_lt]
  obtain ⟨out,ran,sz,reads⟩ := clearFrom (l := l) (m := m) (i := 0) (total := 2*(l.vars+1))
    (by rw [count]; unfold headCount; omega) (by rw [count]; unfold headCount; omega) (by simp)
    (by simpa [count] using enough)
  refine ⟨out,ran,⟨sz,fun q h => ?_,fun q lo _ => ?_⟩,fun f h => ?_⟩
  · rw [reads,count]
    simp only [UInt32.toNat_zero,Nat.add_zero,headCount]
    rw [if_neg (by omega)]
  · rw [reads,count,if_neg (by unfold headCount; omega)]
  · rw [reads,count,if_pos (by simp; omega)]

/-- Every step consumes exactly the current descriptor. The wide branch runs
both consecutive production calls on the intermediate arena. -/
inductive Rows (l : SatLayout) (kept : UInt32) : UInt32 → Array UInt32 → Array UInt32 → Prop where
  | done (m) : Rows l kept kept m m
  | skip {c m out} (more : c < kept) (small : lengthWord l m c < 2)
      (rest : Rows l kept (c+1) m out) : Rows l kept c m out
  | pair {c m mid next out fuel} (more : c < kept) (wide : 2 ≤ lengthWord l m c)
      (first : sat_watch l m c 0 fuel = some ((),mid))
      (second : sat_watch l mid c 1 fuel = some ((),next))
      (rest : Rows l kept (c+1) next out) : Rows l kept c m out

private theorem watchRuns (l : SatLayout) (m : Array UInt32) (c k : UInt32) (fuel : Nat) :
    ∃ out, sat_watch l m c k fuel = some ((),out) := by
  unfold sat_watch
  split <;> exact ⟨_,rfl⟩

theorem rows {l : SatLayout} {m : Array UInt32} {c kept : UInt32} {fuel : Nat}
    (index : c ≤ kept) (enough : kept.toNat-c.toNat < fuel) :
    ∃ out, sat_rebuild_watches_pass.loop2 l m kept c fuel = some (out,kept) ∧ Rows l kept c m out := by
  induction fuel generalizing c m with
  | zero => omega
  | succ f ih =>
    rw [sat_rebuild_watches_pass.loop2]
    by_cases more : c < kept
    · simp only [more,decide_true,if_true]
      have hc : c.toNat < kept.toNat := more
      have succ := increment more
      have idx : c+1 ≤ kept := UInt32.le_iff_toNat_le.mpr (by omega)
      have budget : kept.toNat-(c+1).toNat < f := by omega
      by_cases wide : 2 ≤ lengthWord l m c
      · obtain ⟨mid,first⟩ := watchRuns l m c 0 f
        obtain ⟨next,second⟩ := watchRuns l mid c 1 f
        obtain ⟨out,ran,rest⟩ := ih (m := next) idx budget
        exact ⟨out,by simpa only [show decide (m.getD (l.lengths_at+c).toNat 0 ≥ 2) = true from decide_eq_true wide, if_true, first, second, Option.pure_def, bind, Option.bind_some] using ran, .pair more wide first second rest⟩
      · obtain ⟨out,ran,rest⟩ := ih (m := m) idx budget
        exact ⟨out,by simpa only [show decide (m.getD (l.lengths_at+c).toNat 0 ≥ 2) = false from decide_eq_false wide, Bool.false_eq_true, if_false, Option.pure_def, bind, Option.bind_some] using ran, .skip more (UInt32.not_le.mp wide) rest⟩
    · have eq := UInt32.le_antisymm index (UInt32.not_lt.mp more)
      subst c
      exact ⟨m,by simp,.done m⟩

/-- Both loops use the same extraction fuel. Its required bound is the
maximum of the two lengths plus one. -/
theorem rebuild {l m kept fuel} (layout : ActiveDB.Layout l m)
    (heads : headCount l < fuel) (clauses : kept.toNat < fuel) :
    ∃ empty out, sat_rebuild_watches_pass l m kept fuel = some ((),out) ∧ Frame l m empty ∧
      (∀ f : UInt32, f.toNat < headCount l → empty.getD (l.watch_head_at.toNat+f.toNat) 0 = SAT_NONE) ∧
      Rows l kept 0 empty out := by
  obtain ⟨empty,ran,fr,cleared⟩ := clear layout heads
  obtain ⟨out,installed,trace⟩ := rows (l := l) (m := empty) (c := 0) (kept := kept) (by simp) (by simpa using clauses)
  exact ⟨empty,out,by simp [sat_rebuild_watches_pass,ran,installed],fr,cleared,trace⟩

open WatchCache WatchInstallLists

/-- Bounded, disjoint active rows whose two watched words are valid literal
indices. Empty and unit rows need no watch-head bounds. -/
structure Ready (l : SatLayout) (m : Array UInt32) : Prop where
  layout : ActiveDB.Layout l m
  db : ActiveDB.RepresentedDB l m
  heads : ∀ n, Watched l m n → (watched l m n).toNat < headCount l

theorem Frame.watches {l m out} (fr : Frame l m out) (r : Ready l m) (q : UInt32) :
    Watched l out q ↔ Watched l m q := by
  have h := fr.headers r.layout r.db
  unfold Watched
  rw [h.count_eq]
  constructor <;> rintro ⟨hc,hw⟩ <;> refine ⟨hc,?_⟩
  · rwa [h.widths _ hc] at hw
  · rwa [h.widths _ hc]

theorem Frame.watchedWord {l m out q} (fr : Frame l m out) (r : Ready l m) (h : Watched l m q) :
    watched l out q = watched l m q := by
  have hdr := fr.headers r.layout r.db
  rw [watched_at,watched_at,hdr.starts _ h.1]
  have bound := r.db.store _ h.1
  have wide := h.2
  have side : (q &&& 1).toNat ≤ 1 := UInt32.le_iff_toNat_le.mp UInt32.and_le_right
  have store := r.layout.regions.store
  exact fr.read _ (.inl (by omega))

theorem Frame.ready {l m out} (fr : Frame l m out) (r : Ready l m) : Ready l out := by
  refine ⟨r.layout.of_size fr.size,(fr.headers r.layout r.db).transport r.db,?_⟩
  intro q h
  have prior := (fr.watches r q).mp h
  rw [fr.watchedWord r prior]
  exact r.heads q prior

theorem Frame.write {l : SatLayout} (m : Array UInt32) (q : Nat) (value : UInt32)
    (lo : l.watch_head_at.toNat ≤ q) (hi : q < l.state_at.toNat)
    (outside : q<l.watch_block_at.toNat+2*l.clause_cap.toNat ∨ l.remap_at.toNat≤q) :
    Frame l m (m.setIfInBounds q value) :=
  ⟨by simp,fun _ h => Backtrack.readAway _ (by omega),fun _ low high => Backtrack.readAway _ (by omega)⟩

private theorem liveNode {l m c k} (r : Ready l m) (live : c.toNat < ActiveDB.count l m)
    (wide : 2 ≤ ActiveDB.width l m c) (side : k ≤ 1) : Watched l m (2*c+k) := by
  rw [Watched,(encoded r.layout r.db live side).2.1]
  exact ⟨live,wide⟩

abbrev cursorAt (l : SatLayout) (m : Array UInt32) (c : UInt32) := m.getD (l.remap_at.toNat+c.toNat) 0

theorem installWrites {l m out c k fuel} (r : Ready l m) (live : c.toNat < ActiveDB.count l m)
    (wide : 2 ≤ ActiveDB.width l m c) (side : k ≤ 1) (ran : sat_watch l m c k fuel = some ((),out)) :
    Frame l m out ∧ ∀ q : UInt32, q.toNat < l.clause_cap.toNat →
      cursorAt l out q = if k = 0 ∧ q = c then 2 else cursorAt l m q := by
  let n := 2*c+k
  let f := word l m c k
  let pre := if k = 0 then m.setIfInBounds (l.remap_at+c).toNat 2 else m
  let tail := pre.setIfInBounds (l.watch_next_at+n).toNat (pre.getD (l.watch_head_at+f).toNat 0)
  let linked := tail.setIfInBounds (l.watch_head_at+f).toNat n
  have rep : out = linked.setIfInBounds (l.watch_block_at+n).toNat
      (linked.getD (l.store_at + linked.getD (l.starts_at+c).toNat 0 + (1-k)).toNat 0) := by
    by_cases eq : k = 0 <;> simpa [sat_watch,n,f,word,literal,pre,tail,linked,eq] using ran.symm
  have valid := r.heads _ (liveNode r live wide side)
  rw [watched_encoded r.layout r.db live wide side] at valid
  change f.toNat < 2*(l.vars.toNat+1) at valid
  have node : n.toNat < 2*l.clause_cap.toNat := (encoded r.layout r.db live side).2.2.2.1
  have h := r.layout.regions.heads
  have lk := r.layout.regions.links
  have bl := r.layout.regions.blocks
  have sc := r.layout.scratch
  have st := r.layout.state
  have cap := r.db.bounded
  have top := l.state_at.toNat_lt
  have cursor := Backtrack.addAddr l.remap_at c (by omega)
  have link := Backtrack.addAddr l.watch_next_at n (by omega)
  have head := Backtrack.addAddr l.watch_head_at f (by omega)
  have block := Backtrack.addAddr l.watch_block_at n (by omega)
  have preFrame : Frame l m pre := by
    by_cases eq : k = 0
    · simp only [pre,if_pos eq]
      apply Frame.write <;> rw [cursor] <;> omega
    · simpa [pre,eq] using Frame.refl l m
  have tailFrame : Frame l pre tail := Frame.write _ _ _ (by rw [link]; omega) (by rw [link]; omega) (by rw [link]; omega)
  have linkedFrame : Frame l tail linked := Frame.write _ _ _ (by rw [head]; omega) (by rw [head]; omega) (by rw [head]; omega)
  rw [rep]
  refine ⟨((preFrame.trans tailFrame).trans linkedFrame).trans
    (Frame.write _ _ _ (by rw [block]; omega) (by rw [block]; omega) (by rw [block]; omega)),?_⟩
  intro q hq
  let j := l.remap_at.toNat+q.toNat
  have b : (l.watch_block_at+n).toNat ≠ j := by dsimp [j]; rw [block]; omega
  have h : (l.watch_head_at+f).toNat ≠ j := by dsimp [j]; rw [head]; omega
  have t : (l.watch_next_at+n).toNat ≠ j := by dsimp [j]; rw [link]; omega
  change (linked.setIfInBounds _ _).getD j 0 = _
  rw [Backtrack.readAway _ b, show linked.getD j 0 = tail.getD j 0 from Backtrack.readAway _ h,
    show tail.getD j 0 = pre.getD j 0 from Backtrack.readAway _ t]
  by_cases eq : k = 0
  · have fits := r.layout.cursors.1
    simp only [pre,eq,ite_true,true_and,cursor]
    rw [Backtrack.readWrite _ _ _ _ (by omega)]
    simp [j,UInt32.toNat_inj,cursorAt]
  · simp [pre,eq,j,cursorAt]

private theorem lengthRead {l m c} (r : Ready l m) (live : c.toNat < ActiveDB.count l m) :
    (lengthWord l m c).toNat = ActiveDB.width l m c := by
  have := r.db.bounded
  have := r.layout.lengths
  have := l.store_at.toNat_lt
  rw [lengthWord, Backtrack.addAddr _ _ (by omega)]

-- The active subset before descriptor c. An empty or unit row is excluded
-- even when there are stale words in its physical node slots.
def Earlier (l : SatLayout) (m : Array UInt32) (c n : UInt32) :=
  Watched l m n ∧ (owner n).toNat < c.toNat

structure Installed (l : SatLayout) (m : Array UInt32) (nodes : UInt32 → Prop) : Prop where
  lists : ∃ lists, State l m nodes lists
  cache : ∀ q, nodes q → cached l m q = opposite l m q
  cursors : ∀ q, nodes q → q &&& 1 = 0 → cursorAt l m (owner q) = 2

theorem Installed.congr {l m nodes nodes'} (h : Installed l m nodes)
    (same : ∀ q, nodes q ↔ nodes' q) : Installed l m nodes' := by
  obtain ⟨lists,state⟩ := h.lists
  exact ⟨⟨lists,state.congr same (fun _ _ => rfl)⟩,
    fun q hq => h.cache q ((same q).mpr hq), fun q hq => h.cursors q ((same q).mpr hq)⟩

private theorem Installed.one {l m out c k fuel nodes} (ins : Installed l m nodes) (r : Ready l m)
    (live : c.toNat < ActiveDB.count l m) (wide : 2 ≤ ActiveDB.width l m c)
    (side : k ≤ 1) (fresh : ¬nodes (2*c+k)) (ran : sat_watch l m c k fuel = some ((),out)) :
    Frame l m out ∧ Installed l out (fun q => q = 2*c+k ∨ nodes q) := by
  obtain ⟨lists,state⟩ := ins.lists
  obtain ⟨fr,cursor⟩ := installWrites r live wide side ran
  have head := r.heads _ (liveNode r live wide side)
  have next := state.install r.layout r.db live wide side head fresh ran
  rw [watched_encoded r.layout r.db live wide side] at head
  have stores := WatchCache.install r.layout r.db live wide side head ran
  obtain ⟨_,own,par,_⟩ := encoded r.layout r.db live side
  have active {q} (inSet : q = 2*c+k ∨ nodes q) : Watched l m q :=
    inSet.elim (fun eq => eq ▸ liveNode r live wide side) (state.active q)
  refine ⟨fr,⟨_,next⟩,?_,?_⟩
  · intro q inSet
    have w := active inSet
    rw [stores.cache q (boundedNode r.db w),stores.words q w]
    by_cases eq : q = 2*c+k
    · simp [eq]
    · simpa only [if_neg eq] using ins.cache q (inSet.resolve_left eq)
  · intro q inSet even
    have w := (active inSet).1
    have bound := r.db.bounded
    rw [cursor _ (by omega)]
    by_cases eq : q = 2*c+k
    · subst q
      rw [par] at even
      rw [if_pos ⟨even,own⟩]
    · split
      · rfl
      · exact ins.cursors q (inSet.resolve_left eq) even

private theorem sameOwner {l m c} (r : Ready l m) (live : c.toNat < ActiveDB.count l m) (q : UInt32) :
    (owner q).toNat = c.toNat ↔ q = 2*c+0 ∨ q = 2*c+1 := by
  have a := (encoded r.layout r.db live (k := 0) (by decide)).1
  have b := (encoded r.layout r.db live (k := 1) (by decide)).1
  rw [WatchCache.index,← UInt32.toNat_inj (a := q) (b := 2*c+0),← UInt32.toNat_inj (a := q) (b := 2*c+1),a,b]
  change q.toNat/2 = c.toNat ↔ q.toNat = 2*c.toNat+0 ∨ q.toNat = 2*c.toNat+1
  omega

private theorem Rows.finish {l kept c m out} (trace : Rows l kept c m out) (r : Ready l m)
    (count : kept.toNat = ActiveDB.count l m) (ins : Installed l m (Earlier l m c)) :
    Frame l m out ∧ Installed l out (Earlier l out kept) := by
  induction trace with
  | done m => exact ⟨Frame.refl _ _,ins⟩
  | @skip c m out more small _ ih =>
    have hc : c.toNat < kept.toNat := more
    have live : c.toNat < ActiveDB.count l m := count ▸ hc
    have sm : ActiveDB.width l m c < 2 := (lengthRead r live) ▸ (UInt32.lt_iff_toNat_lt.mp small)
    apply ih r count (ins.congr ?_)
    intro q
    unfold Earlier
    rw [increment more]
    constructor
    · rintro ⟨w,lt⟩; exact ⟨w,by omega⟩
    · rintro ⟨w,lt⟩
      have ne : (owner q).toNat ≠ c.toNat := by
        intro eq
        have same := UInt32.toNat_inj.mp eq
        have width := w.2; rw [same] at width; omega
      exact ⟨w,by omega⟩
  | @pair c m mid next out fuel more wide first second _ ih =>
    have hc : c.toNat < kept.toNat := more
    have live : c.toNat < ActiveDB.count l m := count ▸ hc
    have width : 2 ≤ ActiveDB.width l m c := (lengthRead r live) ▸ (UInt32.le_iff_toNat_le.mp wide)
    have a := encoded r.layout r.db live (k := 0) (by decide)
    have b := encoded r.layout r.db live (k := 1) (by decide)
    have freshA : ¬ Earlier l m c (2*c+0) := by simp only [Earlier,a.2.1,Nat.lt_irrefl,and_false,not_false_eq_true]
    have freshB : ¬ (2*c+1 = 2*c+0 ∨ Earlier l m c (2*c+1)) := by
      simp [Earlier,b.2.1]
    obtain ⟨f1,i1⟩ := ins.one r live width (by decide) freshA first
    have r1 := f1.ready r
    have hdr := f1.headers r.layout r.db
    obtain ⟨f2,i2⟩ := i1.one r1 (hdr.count_eq ▸ live) (hdr.widths _ live ▸ width) (by decide) freshB second
    have both := f1.trans f2
    have nextReady := both.ready r
    have index : ∀ q, (q = 2*c+1 ∨ q = 2*c+0 ∨ Earlier l m c q) ↔ Earlier l next (c+1) q := by
      intro q
      unfold Earlier
      rw [both.watches r,increment more]
      constructor
      · rintro (eq | eq | ⟨w,lo⟩)
        · subst q; exact ⟨liveNode r live width (by decide),by rw [b.2.1]; omega⟩
        · subst q; exact ⟨liveNode r live width (by decide),by rw [a.2.1]; omega⟩
        · exact ⟨w,by omega⟩
      · rintro ⟨w,lo⟩
        by_cases old : (owner q).toNat < c.toNat
        · exact Or.inr (.inr ⟨w,old⟩)
        · rcases (sameOwner r live q).mp (by omega) with eq | eq
          · exact Or.inr (.inl eq)
          · exact Or.inl eq
    obtain ⟨rest,done⟩ := ih nextReady (count.trans (both.headers r.layout r.db).count_eq.symm) (i2.congr index)
    exact ⟨both.trans rest,done⟩

/-- All physically reachable lists contain exactly the eligible watched nodes,
once per list; their cache words and live wide-row cursors have been installed. -/
structure Rebuilt (l : SatLayout) (m : Array UInt32) : Prop where
  lists : ∃ lists, State l m (Watched l m) lists
  cache : Exact l m
  cursors : ∀ c, c.toNat < ActiveDB.count l m → 2 ≤ ActiveDB.width l m c → cursorAt l m c = 2

/-- Finish any suffix of an already partially installed database. -/
theorem Rows.complete {l m out kept c} (trace : Rows l kept c m out) (r : Ready l m)
    (count : kept.toNat = ActiveDB.count l m) (before : Installed l m (Earlier l m c)) :
    Frame l m out ∧ Rebuilt l out := by
  obtain ⟨fr,final⟩ := trace.finish r count before
  have outReady := fr.ready r
  have cap := (fr.headers r.layout r.db).count_eq.trans count.symm
  have all : ∀ q, Earlier l out kept q ↔ Watched l out q := by
    intro q
    exact ⟨And.left,fun w => ⟨w,by rw [← cap]; exact w.1⟩⟩
  have complete := final.congr all
  refine ⟨fr,complete.lists,complete.cache,?_⟩
  intro c live wide
  have pair := encoded outReady.layout outReady.db live (k := 0) (by decide)
  have cell := complete.cursors _ (liveNode outReady live wide (k := 0) (by decide)) pair.2.2.1
  simpa only [pair.2.1] using cell

theorem rebuilt {l m kept fuel} (r : Ready l m) (count : kept.toNat = ActiveDB.count l m)
    (heads : headCount l < fuel) (clauses : kept.toNat < fuel) :
    ∃ out, sat_rebuild_watches_pass l m kept fuel = some ((),out) ∧ Frame l m out ∧ Rebuilt l out := by
  obtain ⟨empty,out,ran,clearFrame,cleared,trace⟩ := rebuild r.layout heads clauses
  have emptyReady := clearFrame.ready r
  have header := clearFrame.headers r.layout r.db
  have start : Installed l empty (fun _ => False) :=
    ⟨⟨_,State.empty cleared⟩,by simp,by simp⟩
  have none : ∀ q, False ↔ Earlier l empty 0 q := by simp [Earlier]
  obtain ⟨inst,final⟩ := trace.complete emptyReady (count.trans header.count_eq.symm) (start.congr none)
  exact ⟨out,ran,clearFrame.trans inst,final⟩

end Oak.SATPropagation.WatchRebuild
