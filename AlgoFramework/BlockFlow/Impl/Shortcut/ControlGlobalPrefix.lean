import BlockFlow.Impl.Shortcut.ControlGlobalStep
import Engine.Library.ShortcutZeroPrefix

/-! The exact global step has a zero flag at every strict
prefix. Selection and local work retain a positive active
count. After committing the vertex, the flag remains zero
until the complete notification suffix is consumed. -/

namespace BlockFlow.Impl.Shortcut.StoreWords

open Engine Engine.Library Engine.Priority Engine.Library.ShortcutControlWords Engine.Library.ShortcutStoreWords BlockFlow.Gen.Shortcut

variable {V : Type} [DecidableEq V] [Fintype V] {k : Nat}

-- Sketch: Reuse the two exact prefix simulations to reach
-- the last balanced local state. Its positive remaining
-- count rules out both early failure and early success.
-- The final active-bit update starts a zero-flag cursor
-- loop, which ends only after its final notification.
theorem global_step_prefix {D : Nat} (hD : 0 < D) {idx : V ↪ Fin k} {x : WordState} {s : GlobalStore V}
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
    ZeroPrefix x (globalStepCount sel loc) := by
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
  have hcount₂ : notificationCount y₂=loc.touched.length := by rw [h₂.notification_eq,h₁.notification_eq]; simp
  have hcount₃ : notificationCount y₃=loc.touched.length := by rw [he₃]; exact hcount₂
  have hcur₃ : notificationCursor y₃=0 := by rw [he₃]; rfl
  let a := sel.pops+(loc.pairs+loc.skipped)
  have hy₂ : reverseStep^[a] x = y₂ := by unfold a y₂ y₁; rw [Nat.add_comm sel.pops,Function.iterate_add_apply]
  have hrem₂ : 0 < remaining y₂ := by rw [h₂.remaining_eq,h₁.remaining_eq,h.remaining_eq]; exact hne
  have hflag₂ : flag y₂=0 := h₂.flag_eq
  have hpre : ZeroPrefix x a := fun j hj => positive_prefix x hf (by rw [hy₂]; exact hflag₂) (by rw [hy₂]; exact hrem₂) j (by omega)
  have hpre' : ZeroPrefix x (a+1) := ZeroPrefix.append hpre (by rw [hy₂]; exact ZeroPrefix.one hflag₂)
  have hy₃ : reverseStep^[a+1] x=y₃ := by rw [Function.iterate_succ_apply',hy₂]
  have hpre₃ : ZeroPrefix y₃ (loc.touched.length+1) := by
    intro j hj
    exact (notify_prefix y₃ hphase₃ hflag₃ j (by rw [hcount₃,hcur₃]; omega)).2.1
  have hh := ZeroPrefix.append hpre' (hy₃.symm ▸ hpre₃)
  convert hh using 1
  unfold globalStepCount a
  omega

end BlockFlow.Impl.Shortcut.StoreWords
