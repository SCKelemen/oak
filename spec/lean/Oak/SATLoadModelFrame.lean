import Oak.SATLoadRows

/-! Reads, flags, and unit enqueues in the source loader preserve the models
of the already published rows. -/
namespace Oak.SATPropagation.FormulaLoad
open Oak WatchLoad SATEnqueue WatchVisit.Semantics

theorem frame_completes {l m out} (s : LoaderState l m)
    (same : ∀ r i, preserved r i → i < cap l r → get l out r i=get l m r i)
    (a : RupCheck.Assignment) : ActiveDB.Completes l out a ↔ ActiveDB.Completes l m a := by
  have hdr := s.framed_headers same
  apply and_congr _ (ActiveDB.models_iff hdr a _)
  · unfold Extends
    exact forall_congr' (fun v => forall_congr' (fun hv => by
      rw [show value l out v=value l m v from same .assign v (by simp [preserved]) hv]))
  · intro c hc
    rw [ActiveDB.decode_eq hdr hc]
    intro i hi
    have span := s.world.installed.db.store _ hc
    simpa only [WatchLoad.get,addr,base,Nat.add_assoc] using same .store
      (ActiveDB.start l m c+i) (by simp [preserved]) (by change _<l.store_cap.toNat; omega)

private theorem flag_cell {l m} (s : LoaderState l m) (k x : UInt32) (hi : k.toNat<40)
    (r : Region) (i : Nat) (bound : i<cap l r) (away : r=.state → i≠k.toNat) :
    get l (setState l m k x) r i=get l m r i := by
  have ad := address s.layout .state (i:=k) hi
  change (l.state_at+k).toNat=_ at ad
  unfold setState
  rw [ad]
  change get l (put l m .state k.toNat x) r i=_
  rw [write_read s.layout rfl .state r hi bound,if_neg (fun h => away h.1 h.2)]

theorem flag_completes {l m} (s : LoaderState l m) (k x : UInt32) (hi : k.toNat<40)
    (flag : k.toNat≠0 ∧ k.toNat≠1 ∧ k.toNat≠3 ∧ k.toNat≠4)
    (a : RupCheck.Assignment) :
    ActiveDB.Completes l (setState l m k x) a ↔ ActiveDB.Completes l m a := by
  apply frame_completes s _ a
  intro r i keep bound
  exact flag_cell s k x hi r i bound (fun state => by
    rcases keep.2.2 state with eq | eq | eq | eq <;> omega)

/-- Flag stores preserve the temporary marks and normalized literals. -/
theorem flag_other {l m} (s : LoaderState l m) (k x : UInt32) (hi : k.toNat<40)
    {r : Region} (different : r≠.state) (i : Nat) (bound : i<cap l r) :
    get l (setState l m k x) r i=get l m r i :=
  flag_cell s k x hi r i bound (fun bad => (different bad).elim)

private theorem enqueue_seen {l m out w c fuel} (s : LoaderState l m) (room : Ready l m w)
    (run : sat_enqueue l m w c fuel=some ((),out)) (v : Nat) (hv : v<l.vars.toNat) :
    get l out .seen v=get l m .seen v := by
  have apart (r : Region) (i : Nat) (ne : Region.seen≠r) (bound : i<cap l r) :=
    s.layout.apart .seen r v i ne hv bound
  have poles := signed_poles room.variableValid
  have unchanged := (of_run room run).frame _ (apart .assign _ (by decide) room.variableValid)
    (apart .level _ (by decide) room.variableValid) (apart .reason _ (by decide) room.variableValid)
    (apart .trail _ (by decide) room.trailRoom) (apart .state 3 (by decide) (by simp [cap]))
    (apart .signed _ (by decide) poles.1) (apart .signed _ (by decide) poles.2)
  simp only [WatchLoad.get,Array.getD_eq_getD_getElem?,unchanged]

/-- Setting a free variable to the literal of its published unit clause adds
a constraint that every model of the database already satisfies. -/
theorem unit_models {l m out c fuel} (s : LoaderState l m)
    (valid : varIndex (get l m .scratch 0)<l.vars.toNat)
    (forced : ∀ a, ActiveDB.Models l m a → RupCheck.Holds a (SATModel.literal (get l m .scratch 0)))
    (run : unitAction l m c fuel=some out) :
    (∀ a, ActiveDB.Completes l out a ↔ ActiveDB.Completes l m a) ∧
    ∀ v, v<l.vars.toNat → get l out .seen v=get l m .seen v := by
  let w := m.getD l.learnt_at.toNat 0
  have atZero : get l m .scratch 0 = w := by simp [WatchLoad.get,addr,base,w]
  rw [atZero] at valid forced
  have ad := address s.layout .assign (i:=w/2) (by
    simpa only [UInt32.toNat_div,show (2:UInt32).toNat=2 by rfl,cap,varIndex] using valid)
  change (l.assign_at+w/2).toNat=_ at ad
  unfold unitAction at run
  change (if m.getD (l.assign_at+w/2).toNat 0 == 0 then _ else _) = _ at run
  split at run
  · rename_i free
    have zero : value l m (varIndex w)=0 := by
      rw [ad] at free
      simpa only [beq_iff_eq,addr,base,UInt32.toNat_div,show (2:UInt32).toNat=2 by rfl,value,varIndex] using free
    obtain ⟨⟨u,b⟩,ran,last⟩ := Option.bind_eq_some_iff.mp run
    cases u
    obtain rfl : b=out := Option.some.inj last
    have ready := s.world.trail.ready s.world.storage valid zero
    obtain ⟨hdr,clause⟩ := ActiveDB.enqueue_frame s.world.layout s.world.installed.db ready ran
    refine ⟨fun a => ?_,enqueue_seen s ready ran⟩
    unfold ActiveDB.Completes
    rw [ActiveDB.models_iff hdr a (fun c hc => by rw [clause c hc]),enqueue_extends zero ready (of_run ready ran)]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,forced a h.2⟩,h.2⟩⟩
  · split at run
    · obtain rfl := Option.some.inj run
      exact ⟨fun _ => Iff.rfl,fun _ _ => rfl⟩
    · obtain rfl := Option.some.inj run
      exact ⟨flag_completes s _ _ (by decide) (by decide),flag_other s ST_PENDING c (by decide) (r:=.seen) (by decide)⟩

end Oak.SATPropagation.FormulaLoad
