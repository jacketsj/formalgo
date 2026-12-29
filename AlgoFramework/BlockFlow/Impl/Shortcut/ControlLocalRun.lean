import BlockFlow.Impl.Shortcut.ControlPairRun
import BlockFlow.Gen.Shortcut.Store.LocalRun

/-! A complete indexed local elimination uses exactly its
pair count plus skipped-head count in the physical phase.
The result retains the original chronological notification
list and the precise local cost counters. -/

namespace BlockFlow.Impl.Shortcut.StoreWords

open Engine Engine.Library Engine.Library.ShortcutControlWords Engine.Library.ShortcutStoreWords BlockFlow.Gen.Shortcut

variable {V : Type*} [DecidableEq V] [Fintype V] {k : Nat}

-- Sketch: A zero-pair local path leaves every field and
-- retained notification unchanged.
theorem LocalExec.refl {idx : V ↪ Fin k} {D : Nat} {x : WordState} {t : ArcStore V}
    (h : Rep D idx (store x) t) (hp : phase x=2) (hf : flag x=0) (hz : notificationCursor x=0) :
    LocalExec idx D x x t 0 0 [] := by
  refine ⟨h,hp,hf,hz,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl⟩
  simp

-- Sketch: All immutable fields agree across consecutive
-- local chunks. Counts add, notification prefixes append
-- in chronological order and scalar fuel subtracts their
-- combined number of microsteps.
theorem LocalExec.trans {idx : V ↪ Fin k} {D : Nat} {x y z : WordState} {t u : ArcStore V}
    {N M S R : Nat} {a b : List V} (h : LocalExec idx D x y t N S a) (g : LocalExec idx D y z u M R b) :
    LocalExec idx D x z u (N+M) (S+R) (a++b) := by
  refine ⟨g.represented,g.phase_eq,g.flag_eq,g.notification_zero,g.vertex_eq.trans h.vertex_eq,g.vertices_eq.trans h.vertices_eq,
    g.remaining_eq.trans h.remaining_eq,g.seed_eq.trans h.seed_eq,g.queue_eq.trans h.queue_eq,g.active_eq.trans h.active_eq,
    ?_,?_,g.pushes_eq.trans h.pushes_eq,g.pops_eq.trans h.pops_eq,g.comparisons_eq.trans h.comparisons_eq,?_,?_,g.buffer_eq.trans h.buffer_eq,g.arena_eq.trans h.arena_eq,?_⟩
  · rw [g.pairs_eq,h.pairs_eq]; omega
  · rw [g.skipped_eq,h.skipped_eq]; omega
  · rw [g.notification_eq,h.notification_eq,List.length_append]; omega
  · rw [g.touched_eq,h.touched_eq,List.map_append,List.append_assoc]
  · rw [g.fuel_eq,h.fuel_eq]; omega

-- Sketch: The reference recursion chooses one balanced
-- pairing followed by its remaining path. The physical
-- pair theorem supplies the exact first chunk, and the
-- residual slot and notification capacities follow from
-- the reference two-fresh-handle bound. Then compose the
-- induction hypothesis at the actual new state.
theorem local_runFuel_exec {D : Nat} (hD : 0 < D) {idx : V ↪ Fin k} {x : WordState} {t : ArcStore V}
    (h : Rep D idx (store x) t) (ht : t.Valid) (hv : ∀ a ∈ t.view,a.Valid) {v : V}
    (hvertex : vertex x=(idx v).val) (hp : phase x=2) (hf : flag x=0) (hz : notificationCursor x=0)
    (hb : balance t.view v=0) (fuel₀ : Nat) {r : ArcStore.LocalRunResult V} (hr : ArcStore.runLocalFuel v t fuel₀ = some r)
    (hcap : used (store x)+2*r.pairs ≤ (slots (store x)).length)
    (hbuf : notificationCount x+r.touched.length ≤ (touched x).length) :
    LocalExec idx D x (reverseStep^[r.pairs+r.skipped] x) r.store r.pairs r.skipped r.touched := by
  induction fuel₀ generalizing x t r with
  | zero =>
    unfold ArcStore.runLocalFuel at hr
    by_cases hzero : t.degrees v=0
    · simp [hzero] at hr; subst r
      exact LocalExec.refl h hp hf hz
    · simp [hzero] at hr
  | succ j ih =>
    by_cases hzero : t.degrees v=0
    · simp [ArcStore.runLocalFuel,hzero] at hr; subst r
      exact LocalExec.refl h hp hf hz
    · obtain ⟨p,hpair,hps,hpath,hfresh,htouched,_⟩ := ArcStore.pairStep_correct ht hv hb (Nat.pos_of_ne_zero hzero)
      obtain ⟨lp,hview⟩ := hpath
      have hv' : ∀ a ∈ p.store.view,a.Valid := hview ▸ lp.next_valid hv
      have hb' : balance p.store.view v=0 := hview ▸ (lp.next_balance v).trans hb
      cases hrest : ArcStore.runLocalFuel v p.store j with
      | none => simp [ArcStore.runLocalFuel,hzero,hpair,hrest] at hr
      | some s =>
        simp [ArcStore.runLocalFuel,hzero,hpair,hrest] at hr
        subst r
        change used (store x)+2*(1+s.pairs) ≤ (slots (store x)).length at hcap
        have hpairCap : used (store x)+2 ≤ (slots (store x)).length := by omega
        have hpairBuf : notificationCount x+2 ≤ (touched x).length := by simp [htouched] at hbuf; omega
        let y := reverseStep^[p.skipped+1] x
        have hfirst : LocalExec idx D x y p.store 1 p.skipped p.touched := local_pair_exec hD h ht hv hvertex hp hf hz (Nat.pos_of_ne_zero hzero) hpair hpairCap hpairBuf
        have hycap : used (store y)+2*s.pairs ≤ (slots (store y)).length := by
          rw [hfirst.represented.cursor,hfirst.arena_eq]
          have hcur := h.cursor
          omega
        have hybuf : notificationCount y+s.touched.length ≤ (touched y).length := by
          rw [hfirst.notification_eq,hfirst.buffer_eq]
          simp [List.length_append] at hbuf
          omega
        have hend := ih hfirst.represented hps hv' (hfirst.vertex_eq.trans hvertex) hfirst.phase_eq hfirst.flag_eq hfirst.notification_zero hb' hrest hycap hybuf
        have hc := hfirst.trans hend
        have he : 1+s.pairs+(p.skipped+s.skipped) = s.pairs+s.skipped+(p.skipped+1) := by omega
        change LocalExec idx D x (reverseStep^[1+s.pairs+(p.skipped+s.skipped)] x) _ _ _ _
        rw [he,Function.iterate_add_apply]
        exact hc

-- Sketch: The complete local run's prescribed degree fuel
-- is exactly the reference invocation's starting degree.
theorem local_run_exec {D : Nat} (hD : 0 < D) {idx : V ↪ Fin k} {x : WordState} {t : ArcStore V}
    (h : Rep D idx (store x) t) (ht : t.Valid) (hv : ∀ a ∈ t.view,a.Valid) {v : V}
    (hvertex : vertex x=(idx v).val) (hp : phase x=2) (hf : flag x=0) (hz : notificationCursor x=0)
    (hb : balance t.view v=0) {r : ArcStore.LocalRunResult V} (hr : t.runLocal v = some r)
    (hcap : used (store x)+2*r.pairs ≤ (slots (store x)).length)
    (hbuf : notificationCount x+r.touched.length ≤ (touched x).length) :
    LocalExec idx D x (reverseStep^[r.pairs+r.skipped] x) r.store r.pairs r.skipped r.touched :=
  local_runFuel_exec hD h ht hv hvertex hp hf hz hb _ hr hcap hbuf

end BlockFlow.Impl.Shortcut.StoreWords
