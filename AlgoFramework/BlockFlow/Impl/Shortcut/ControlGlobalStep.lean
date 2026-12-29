import BlockFlow.Impl.Shortcut.ControlCommitPhase
import BlockFlow.Impl.Shortcut.ControlSelectRun
import BlockFlow.Gen.Shortcut.Store.GlobalStep

/-! # Exact physical simulation of one reference global step

Selection, local elimination, active-bit commit, reverse
notifications, and the final phase change compose into
exactly the original `GlobalStore.commit`. The work count
is the sum of actual pops, pairings, stale inspections,
notification visits and two phase changes. -/

namespace BlockFlow.Impl.Shortcut.StoreWords

open Engine Engine.Library Engine.Priority Engine.Library.ShortcutControlWords Engine.Library.ShortcutStoreWords BlockFlow.Gen.Shortcut

variable {V : Type} [DecidableEq V] [Fintype V] {k : Nat}

structure GlobalRep (idx : V ↪ Fin k) (D : Nat) (x : WordState) (s : GlobalStore V) : Prop where
  represented : Rep D idx (store x) s.store
  heap : heapRep idx x s.heap
  active_cells : activeRep idx x s.active
  active_length : (active x).length=vertices x
  phase_eq : phase x=1
  flag_eq : flag x=if s.remainingCount=0 then 1 else 0
  remaining_eq : remaining x=s.remainingCount
  pair_eq : pairs x=s.pairs
  skipped_eq : skipped x=s.skipped
  push_eq : pushes x=s.pushes
  pop_eq : pops x=s.pops
  comparison_eq : comparisons x=s.charge

def globalStepCount (sel : SelectResult (heapQ V)) (loc : ArcStore.LocalRunResult V) : Nat := sel.pops+loc.pairs+loc.skipped+loc.touched.length+2

structure GlobalExec (idx : V ↪ Fin k) (D : Nat) (x y : WordState) (s next : GlobalStore V) (steps : Nat) : Prop where
  represented : GlobalRep idx D y next
  vertices_eq : vertices y=vertices x
  buffer_eq : (touched y).length=(touched x).length
  slots_eq : (slots (store y)).length=(slots (store x)).length
  heap_length : y.1.2.2.1.2.length=x.1.2.2.1.2.length
  frame_length : y.1.2.2.2.length=x.1.2.2.2.length
  depth_eq : y.1.1=x.1.1
  heapUsed_le : y.1.2.2.1.1 ≤ x.1.2.2.1.1+x.1.1*(next.pops-s.pops)+(x.1.1+1)*(next.pushes-s.pushes)
  fuel_eq : fuel y=fuel x-steps

-- Sketch: Each subphase is the exact source operation,
-- with sufficient room provided by the source's counted
-- pair, pop and notification list lengths. The two final
-- phase-control steps preserve the newly represented
-- store and heap and update only activity and termination.
theorem global_step_exec {D : Nat} (hD : 0 < D) {idx : V ↪ Fin k} {x : WordState} {s : GlobalStore V}
    (h : GlobalRep idx D x s) (hs : s.Valid) (hvalid : ∀ a ∈ s.store.view,a.Valid)
    (hb : ∀ v,s.active v=true → balance s.store.view v=0) (hne : 0 < s.remainingCount)
    {sel : SelectResult (heapQ V)} (hsel : takeLiveFuel (heapM V) s.active s.store.degrees s.queueLen s.heap=some sel)
    (hselSpec : SelectSpec s.active s.store.degrees s.heap sel)
    {loc : ArcStore.LocalRunResult V} (hloc : s.store.runLocal sel.vertex=some loc) (hlocSpec : ArcStore.LocalRunSpec s.store sel.vertex loc)
    (C : Nat) (hC : ((heapQ V).contents s.heap).length≤C)
    (hH : 2*Nat.clog 2 (C+1)+2≤x.1.1)
    (hC' : ((heapQ V).contents sel.queue).length+(GlobalStore.notifications (Function.update s.active sel.vertex false) loc.store.degrees loc.touched).length≤C)
    (hslot : used (store x)+2*loc.pairs ≤ (slots (store x)).length) (hbuf : loc.touched.length≤(touched x).length)
    (hroom : HeapWords.room x.1 (x.1.1*sel.pops+(x.1.1+1)*(GlobalStore.notifications (Function.update s.active sel.vertex false) loc.store.degrees loc.touched).length)) :
    GlobalExec idx D x (reverseStep^[globalStepCount sel loc] x) s (s.commit sel loc) (globalStepCount sel loc) := by
  let on := Function.update s.active sel.vertex false
  let ns := GlobalStore.notifications on loc.store.degrees loc.touched
  let batch := (heapQ V).pushAllMeasured (heapM V).push ns sel.queue
  let next := s.commit sel loc
  have hf : flag x=0 := by rw [h.flag_eq,if_neg hne.ne']
  have hpoproom : HeapWords.room x.1 (x.1.1*sel.pops) := by
    unfold HeapWords.room at hroom ⊢; omega
  let y₁ := reverseStep^[sel.pops] x
  have h₁ : SelectExec idx x y₁ sel := select_run_exec h.represented h.active_cells h.phase_eq h.heap hs.queue C hC hH s.queueLen hsel hpoproom
  have hr₁ : Rep D idx (store y₁) s.store := h₁.store_eq.symm ▸ h.represented
  have hslot₁ : used (store y₁)+2*loc.pairs ≤ (slots (store y₁)).length := by rw [h₁.store_eq]; exact hslot
  have hbuf₁ : notificationCount y₁+loc.touched.length ≤ (touched y₁).length := by rw [h₁.notification_eq,h₁.touched_eq]; simpa using hbuf
  let y₂ := reverseStep^[loc.pairs+loc.skipped] y₁
  have h₂ : LocalExec idx D y₁ y₂ loc.store loc.pairs loc.skipped loc.touched :=
    local_run_exec hD hr₁ hs.store hvalid h₁.vertex_eq h₁.phase_eq (h₁.flag_eq.trans hf) h₁.notification_zero (hb _ hselSpec.live) hloc hslot₁ hbuf₁
  have hvertex₂ : vertex y₂=(idx sel.vertex).val := h₂.vertex_eq.trans h₁.vertex_eq
  have hd₂ : degree (store y₂) (vertex y₂)=0 := by rw [hvertex₂,h₂.represented.deg,hlocSpec.valid.degrees_eq]; exact hlocSpec.complete.isolated
  let y₃ := reverseStep y₂
  have he₃ : y₃=donePair y₂ := finish_local y₂ h₂.phase_eq hd₂
  have hphase₃ : phase y₃=3 := by rw [he₃]; rfl
  have hflag₃ : flag y₃=0 := by rw [he₃]; rfl
  have hstore₃ : store y₃=store y₂ := by rw [he₃]; rfl
  have hr₃ : Rep D idx (store y₃) loc.store := hstore₃.symm ▸ h₂.represented
  have hq₃ : y₃.1=y₁.1 := by rw [he₃]; exact h₂.queue_eq
  have hh₃ : heapRep idx y₃ sel.queue := by unfold heapRep; rw [hq₃]; exact h₁.heap
  have hv₂ : vertices y₂=vertices x := h₂.vertices_eq.trans h₁.vertices_eq
  have ha₂ : activeRep idx y₂ s.active := by
    intro v; unfold activeAt; rw [hv₂,h₂.active_eq,h₁.active_eq]; exact h.active_cells v
  have haLen₂ : (active y₂).length=vertices y₂ := by rw [h₂.active_eq,h₁.active_eq,hv₂]; exact h.active_length
  have ha₃ : activeRep idx y₃ on := by rw [he₃]; exact active_remove ha₂ haLen₂ hselSpec.live hvertex₂
  have hcount₂ : notificationCount y₂=loc.touched.length := by rw [h₂.notification_eq,h₁.notification_eq]; simp
  have hpend₃ : pending idx y₃ loc.touched := by
    rw [he₃]
    change (touched y₂).take (notificationCount y₂-0)=_
    rw [Nat.sub_zero]
    change touchedPrefix y₂=_
    rw [h₂.touched_eq]
    have hz : touchedPrefix y₁=[] := by unfold touchedPrefix; rw [h₁.notification_eq]; rfl
    rw [hz,List.nil_append]
  have hbuf₃ : notificationCount y₃≤(touched y₃).length := by
    rw [he₃]
    change notificationCount y₂≤(touched y₂).length
    rw [hcount₂,h₂.buffer_eq,h₁.touched_eq]; exact hbuf
  have hC₃ : ((heapQ V).contents sel.queue).length+ns.length≤C := hC'
  have hroom₃ : HeapWords.room y₃.1 ((y₃.1.1+1)*ns.length) := by
    unfold HeapWords.room at hroom ⊢
    rw [hq₃,h₁.depth_eq,h₁.heapLength_eq]
    have hu := h₁.heapUsed_le
    change x.1.2.2.1.1+(x.1.1*sel.pops+(x.1.1+1)*ns.length) ≤ _ at hroom
    omega
  let y₄ := reverseStep^[loc.touched.length] y₃
  have h₄ : NotifyExec idx y₃ y₄ batch.1 loc.touched.length ns.length batch.2 :=
    notify_run_exec hr₃ ha₃ hphase₃ hflag₃ hh₃ hselSpec.valid loc.touched hpend₃ hbuf₃ C hC₃ (by rw [hq₃,h₁.depth_eq]; exact hH) hroom₃
  have hcur₄ : notificationCursor y₄=notificationCount y₄ := by
    rw [h₄.cursor_eq,h₄.notification_eq,he₃]
    change 0+loc.touched.length=notificationCount y₂
    rw [hcount₂]; simp
  let y₅ := reverseStep y₄
  have he₅ : y₅=endPhase y₄ := finish_notify y₄ h₄.phase_eq hcur₄
  have hy : reverseStep^[globalStepCount sel loc] x=y₅ := by
    unfold globalStepCount y₅ y₄ y₃ y₂ y₁
    rw [show sel.pops+loc.pairs+loc.skipped+loc.touched.length+2=(sel.pops+(loc.pairs+loc.skipped)+1+loc.touched.length)+1 by omega,Function.iterate_succ_apply']
    rw [show sel.pops+(loc.pairs+loc.skipped)+1+loc.touched.length=loc.touched.length+(sel.pops+(loc.pairs+loc.skipped)+1) by omega,Function.iterate_add_apply,Function.iterate_succ_apply',Nat.add_comm sel.pops (loc.pairs+loc.skipped),Function.iterate_add_apply]
  have hstore₅ : store y₅=store y₂ := by rw [he₅]; change store y₄=_; rw [h₄.store_eq,hstore₃]
  have hq₅ : y₅.1=y₄.1 := by rw [he₅]; rfl
  have hv₃ : vertices y₃=vertices y₂ := by rw [he₃]; rfl
  have hrem₃ : remaining y₃=remaining y₂-1 := by rw [he₃]; rfl
  have hv₅ : vertices y₅=vertices x := by rw [he₅]; change vertices y₄=_; rw [h₄.vertices_eq,hv₃,hv₂]
  have hrem₄ : remaining y₄=next.remainingCount := by
    rw [h₄.remaining_eq,hrem₃,h₂.remaining_eq,h₁.remaining_eq,h.remaining_eq]; rfl
  have haLen₃ : (active y₃).length=vertices y₃ := by rw [he₃]; change ((active y₂).set _ 0).length=vertices y₂; simpa using haLen₂
  have hglobal : GlobalRep idx D y₅ next := by
    refine {
      represented := hstore₅.symm ▸ h₂.represented
      heap := by unfold heapRep; rw [hq₅]; exact h₄.heap
      active_cells := ?_
      active_length := ?_
      phase_eq := ?_
      flag_eq := ?_
      remaining_eq := ?_
      pair_eq := ?_
      skipped_eq := ?_
      push_eq := ?_
      pop_eq := ?_
      comparison_eq := ?_ }
    · intro v; unfold activeAt; rw [he₅]; change (activeAt y₄ (idx v).val ↔ on v=true); unfold activeAt; rw [h₄.vertices_eq,h₄.active_eq]; exact ha₃ v
    · rw [he₅]; change (active y₄).length=vertices y₄; rw [h₄.active_eq,h₄.vertices_eq]; exact haLen₃
    · rw [he₅]; rfl
    · rw [he₅]; change (if remaining y₄=0 then 1 else 0) = _; rw [hrem₄]
    · rw [he₅]; exact hrem₄
    · rw [he₅]; change pairs y₄ = s.pairs+loc.pairs; rw [h₄.pairs_eq,he₃]; change pairs y₂=_; rw [h₂.pairs_eq,h₁.pairs_eq,h.pair_eq]
    · rw [he₅]; change skipped y₄=s.skipped+loc.skipped; rw [h₄.skipped_eq,he₃]; change skipped y₂=_; rw [h₂.skipped_eq,h₁.skipped_eq,h.skipped_eq]
    · rw [he₅]; change pushes y₄=s.pushes+ns.length; rw [h₄.pushes_eq,he₃]; change pushes y₂+ns.length=_; rw [h₂.pushes_eq,h₁.pushes_eq,h.push_eq]
    · rw [he₅]; change pops y₄=s.pops+sel.pops; rw [h₄.pops_eq,he₃]; change pops y₂=_; rw [h₂.pops_eq,h₁.pops_eq,h.pop_eq]
    · rw [he₅]; change comparisons y₄=s.charge+sel.charge+batch.2; rw [h₄.comparisons_eq,he₃]; change comparisons y₂+batch.2=_; rw [h₂.comparisons_eq,h₁.comparisons_eq,h.comparison_eq]
  rw [hy]
  refine ⟨hglobal,hv₅,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [he₅]; change (touched y₄).length=_; rw [h₄.touched_eq,he₃]; change (touched y₂).length=_; rw [h₂.buffer_eq,h₁.touched_eq]
  · rw [hstore₅,h₂.arena_eq,h₁.store_eq]
  · rw [hq₅,h₄.heapLength_eq,hq₃,h₁.heapLength_eq]
  · rw [hq₅,h₄.frameLength_eq,hq₃,h₁.frameLength_eq]
  · rw [hq₅,h₄.depth_eq,hq₃,h₁.depth_eq]
  · rw [hq₅]
    change _≤x.1.2.2.1.1+x.1.1*(s.pops+sel.pops-s.pops)+(x.1.1+1)*(s.pushes+ns.length-s.pushes)
    rw [Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
    have hu := h₄.heapUsed_le
    rw [hq₃,h₁.depth_eq] at hu
    exact hu.trans (Nat.add_le_add_right h₁.heapUsed_le _)
  · rw [he₅]; change fuel y₄-1=fuel x-globalStepCount sel loc
    rw [h₄.fuel_eq,he₃]
    change fuel y₂-1-loc.touched.length-1=_
    rw [h₂.fuel_eq,h₁.fuel_eq]
    unfold globalStepCount
    omega

end BlockFlow.Impl.Shortcut.StoreWords
