import BlockFlow.Impl.Shortcut.ControlNotifyStep

/-! The whole reverse notification interval executes the
source batch `pushAllMeasured`, with one physical visit
per endpoint including inactive skips. -/

namespace BlockFlow.Impl.Shortcut.StoreWords

open Engine Engine.Library Engine.Priority Engine.Library.ShortcutControlWords BlockFlow.Gen.Shortcut

variable {V : Type} [DecidableEq V] [Fintype V] {k : Nat}

-- Sketch: Reverse list induction executes the last endpoint
-- first. Its exact visit shrinks the pending prefix without
-- changing activity or degrees. Remaining arena credit
-- follows from the actual batch length and counted insertion.
theorem notify_run_exec {D : Nat} {idx : V ↪ Fin k} {x : WordState} {t : ArcStore V}
    (h : Rep D idx (store x) t) {on : V → Bool} (ha : activeRep idx x on) (hp : phase x=3) (hf : flag x=0)
    {q : (heapQ V).Rep} (hh : heapRep idx x q) (hv : (heapQ V).Valid q)
    (vs : List V) (hpend : pending idx x vs) (hbuf : notificationCount x ≤ (touched x).length)
    (C : Nat) (hC : ((heapQ V).contents q).length+(GlobalStore.notifications on t.degrees vs).length ≤ C)
    (hH : 2*Nat.clog 2 (C+1)+2 ≤ x.1.1)
    (hroom : HeapWords.room x.1 ((x.1.1+1)*(GlobalStore.notifications on t.degrees vs).length)) :
    let ns := GlobalStore.notifications on t.degrees vs
    let b := (heapQ V).pushAllMeasured (heapM V).push ns q
    NotifyExec idx x (reverseStep^[vs.length] x) b.1 vs.length ns.length b.2 := by
  induction vs using List.reverseRecOn generalizing x q with
  | nil => exact NotifyExec.refl hh hp
  | append_singleton vs v ih =>
    let ns := GlobalStore.notifications on t.degrees vs
    let ms := GlobalStore.notifications on t.degrees [v]
    have he : GlobalStore.notifications on t.degrees (vs++[v]) = ns++ms := by simp [GlobalStore.notifications,ns,ms,List.filter_append,List.map_append]
    rw [he] at hC hroom
    obtain ⟨hcursor,hread⟩ := pending_read hpend hbuf
    let b := (heapQ V).pushAllMeasured (heapM V).push ms q
    let y := reverseStep x
    have hone : NotifyExec idx x y b.1 1 ms.length b.2 := by
      by_cases hact : on v=true
      · have hm : ms=[(v,t.degrees v)] := by simp [ms,GlobalStore.notifications,hact]
        have hd : 1+Leftist.rank q ≤ x.1.1 := by
          have hlen : (Leftist.contents q).length ≤ C := (Nat.le_add_right _ _).trans hC
          have hr := rank_cap hv C x.1.1 hlen hH
          omega
        have hcap : HeapWords.room x.1 (1+x.1.1) := by
          unfold HeapWords.room at hroom ⊢
          rw [hm,List.length_append,List.length_singleton,Nat.mul_add,Nat.mul_one] at hroom
          omega
        unfold b
        rw [hm]
        simpa [Queue.pushAllMeasured] using notify_live_step h ha hp hh hv hcursor hread hact hd hcap
      · have hm : ms=[] := by simp [ms,GlobalStore.notifications,hact]
        unfold b; rw [hm]
        exact notify_dead_step ha hp hf hh hcursor hread hact
    have hbq := (heapQ V).pushAll_spec ms hv
    have hbe := (heapQ V).pushAllMeasured_eq (heapM V).push (heapM V).push_eq ms q
    have hb_eq : b.1 = (heapQ V).pushAll ms q := congrArg Prod.fst hbe
    have hb_valid : (heapQ V).Valid b.1 := hb_eq.symm ▸ hbq.1
    have hb_len : ((heapQ V).contents b.1).length = ms.length+((heapQ V).contents q).length := by
      rw [hb_eq]
      have hl := hbq.2.length_eq
      simpa only [List.length_append] using hl
    have hC' : ((heapQ V).contents b.1).length+ns.length≤C := by rw [hb_len]; simp [List.length_append] at hC; omega
    have hroom' : HeapWords.room y.1 ((y.1.1+1)*ns.length) := by
      unfold HeapWords.room at hroom ⊢
      rw [hone.depth_eq,hone.heapLength_eq]
      rw [List.length_append,Nat.mul_add] at hroom
      exact (Nat.add_le_add_right hone.heapUsed_le _).trans (by omega)
    have h' : Rep D idx (store y) t := hone.store_eq.symm ▸ h
    have ha' : activeRep idx y on := by intro w; unfold activeAt; rw [hone.vertices_eq,hone.active_eq]; exact ha w
    have hp' : pending idx y vs := pending_advance hpend hbuf hone.cursor_eq hone.touched_eq hone.notification_eq
    have hbuf' : notificationCount y ≤ (touched y).length := by rw [hone.notification_eq,hone.touched_eq]; exact hbuf
    have hH' : 2*Nat.clog 2 (C+1)+2 ≤ y.1.1 := hone.depth_eq.symm ▸ hH
    have htail := ih h' ha' hone.phase_eq (hone.flag_eq.trans hf) hone.heap hb_valid hp' hbuf' hC' hH' hroom'
    have hc := hone.trans htail
    simp only [he,List.length_append,List.length_singleton] at ⊢
    rw [Function.iterate_succ_apply,push_batch_append]
    change NotifyExec idx x (reverseStep^[vs.length] y) ((heapQ V).pushAllMeasured (heapM V).push ns b.1).1 (vs.length+1) (ns.length+ms.length) (((heapQ V).pushAllMeasured (heapM V).push ns b.1).2+b.2)
    simpa only [Nat.add_comm] using hc

end BlockFlow.Impl.Shortcut.StoreWords
