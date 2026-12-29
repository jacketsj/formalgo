import BlockFlow.Impl.Shortcut.ControlGlobalPrefix
import BlockFlow.Gen.Shortcut.Store.GlobalRun

/-! The complete physical global path simulates the reference
`runFuel`. Arena room is charged to the remaining logical
counter differences, so every source pop, pair and endpoint
notification fits. The physical microstep count telescopes
exactly to the reference structural counts. -/

namespace BlockFlow.Impl.Shortcut.StoreWords

open Engine Engine.Library Engine.Priority Engine.Library.ShortcutControlWords Engine.Library.ShortcutStoreWords BlockFlow.Gen.Shortcut

variable {V : Type} [DecidableEq V] [Fintype V] {k : Nat}

-- Sketch: Consecutive complete global paths preserve all
-- allocated lengths. The logical cumulative counters are
-- monotone, so the two arena allowances telescope exactly.
theorem GlobalExec.trans {idx : V ↪ Fin k} {D : Nat} {x y z : WordState} {s t u : GlobalStore V} {N M : Nat}
    (h : GlobalExec idx D x y s t N) (g : GlobalExec idx D y z t u M)
    (hp₁ : s.pushes≤t.pushes) (hp₂ : t.pushes≤u.pushes) (hq₁ : s.pops≤t.pops) (hq₂ : t.pops≤u.pops) :
    GlobalExec idx D x z s u (N+M) := by
  refine ⟨g.represented,g.vertices_eq.trans h.vertices_eq,g.buffer_eq.trans h.buffer_eq,g.slots_eq.trans h.slots_eq,
    g.heap_length.trans h.heap_length,g.frame_length.trans h.frame_length,g.depth_eq.trans h.depth_eq,?_,?_⟩
  · have hg := g.heapUsed_le
    rw [h.depth_eq] at hg
    rw [show u.pops-s.pops=(t.pops-s.pops)+(u.pops-t.pops) by omega,
      show u.pushes-s.pushes=(t.pushes-s.pushes)+(u.pushes-t.pushes) by omega,Nat.mul_add,Nat.mul_add]
    exact hg.trans (by have hh := h.heapUsed_le; omega)
  · rw [g.fuel_eq,h.fuel_eq]; omega

theorem GlobalExec.refl {idx : V ↪ Fin k} {D : Nat} {x : WordState} {s : GlobalStore V} (h : GlobalRep idx D x s) :
    GlobalExec idx D x x s s 0 := ⟨h,rfl,rfl,rfl,rfl,rfl,rfl,by simp,rfl⟩

structure RunRoom (x : WordState) (s out : GlobalStore V) (C : Nat) : Prop where
  slots : used (store x)+2*(out.pairs-s.pairs)≤(slots (store x)).length
  buffer : 2*(out.pairs-s.pairs)≤(touched x).length
  heap : HeapWords.room x.1 (x.1.1*(out.pops-s.pops)+(x.1.1+1)*(out.pushes-s.pushes))
  count : out.pushes≤C
  depth : 2*Nat.clog 2 (C+1)+2≤x.1.1

-- Sketch: Source run correctness gives an exact next state
-- and its remaining result. The final cumulative counters
-- bound all intermediate counts. Simulate the first global
-- step with exactly its logical local and queue visits;
-- then use the remaining arena credit in the induction
-- hypothesis. Counter equations telescope without any
-- unpriced state scan.
theorem global_runFuel_exec {D : Nat} (hD : 0 < D) {idx : V ↪ Fin k} {x : WordState} {s out : GlobalStore V}
    (h : GlobalRep idx D x s) (hs : s.Valid) (hv : ∀ a ∈ s.store.view,a.Valid)
    (hb : ∀ v,s.active v=true → balance s.store.view v=0) (f : Nat) (hf : s.remainingCount≤f)
    (hr : s.runFuel f=some out) (C : Nat) (hroom : RunRoom x s out C) :
    ∃ N, GlobalExec idx D x (reverseStep^[N] x) s out N ∧ ZeroPrefix x N ∧
      N+s.pops+s.skipped+3*s.pairs = out.pops+out.skipped+3*out.pairs+2*s.remainingCount := by
  induction f generalizing x s out with
  | zero =>
    have hz : s.remainingCount=0 := by omega
    simp [GlobalStore.runFuel,hz] at hr
    subst out
    exact ⟨0,GlobalExec.refl h,ZeroPrefix.empty x,by omega⟩
  | succ f ih =>
    by_cases hz : s.remainingCount=0
    · simp [GlobalStore.runFuel,hz] at hr
      subst out
      exact ⟨0,GlobalExec.refl h,ZeroPrefix.empty x,by omega⟩
    · have hex : ∃ v,s.active v=true := by
        have hc : 0<s.activeSet.card := hs.count ▸ Nat.pos_of_ne_zero hz
        obtain ⟨v,hv⟩ := Finset.card_pos.mp hc
        exact ⟨v,(s.mem_activeSet _).mp hv⟩
      obtain ⟨sel,hsel,hselSpec,_⟩ := takeLiveFuel_correct (heapM V) s.active s.store.degrees s.queueLen s.heap hs.queue hs.cover hex hs.queueLen.ge _ _ hs.queueLen.ge heap_pop_bound
      obtain ⟨loc,hloc,hlocSpec⟩ := ArcStore.runLocal_correct s.store sel.vertex hs.store hv (hb _ hselSpec.live)
      let next := s.commit sel loc
      have hnext : s.step=some next := by simp [GlobalStore.step,hsel,hloc,next]
      obtain ⟨next',he',hstep⟩  := GlobalStore.step_correct s hs (Nat.pos_of_ne_zero hz) hv hb
      have heq := Option.some.inj (hnext.symm.trans he')
      subst next'
      have hnextValid := hstep.valid
      have hnextCount := hstep.count
      have hnextArc : ∀ a ∈ next.store.view,a.Valid := by
        obtain ⟨v,_,_,pairs,hloc,_,_⟩ := hstep.refines
        exact hloc.valid hv
      have hnextBal : ∀ v,next.active v=true → balance next.store.view v=0 := by
        obtain ⟨u,_,_,pairs,hloc,hrem,_⟩ := hstep.refines
        intro w hw
        have hm : w ∈ next.logical.remaining := (next.mem_activeSet w).mpr hw
        rw [hrem] at hm
        exact (hloc.balance w).trans (hb w ((s.mem_activeSet w).mp (Finset.mem_erase.mp hm).2))
      have hnextFuel : next.remainingCount≤f := by omega
      have hrest : next.runFuel f=some out := by
        unfold GlobalStore.runFuel at hr
        rw [if_neg hz,hnext] at hr
        exact hr
      obtain ⟨out',ho',hfinal⟩  := GlobalStore.runFuel_correct next f hnextValid hnextArc hnextBal hnextFuel
      have hout := Option.some.inj (hrest.symm.trans ho')
      subst out'
      let ns := GlobalStore.notifications (Function.update s.active sel.vertex false) loc.store.degrees loc.touched
      have hpn : next.pairs=s.pairs+loc.pairs := rfl
      have hqn : next.pops=s.pops+sel.pops := rfl
      have hpushn : next.pushes=s.pushes+ns.length := rfl
      have hsn : next.skipped=s.skipped+loc.skipped := rfl
      have hpd : out.pairs-s.pairs=loc.pairs+(out.pairs-next.pairs) := by have := hfinal.pairs_mono; omega
      have hqd : out.pops-s.pops=sel.pops+(out.pops-next.pops) := by have := hfinal.pop_mono; omega
      have hpushd : out.pushes-s.pushes=ns.length+(out.pushes-next.pushes) := by have := hfinal.push_mono; omega
      have hcap : used (store x)+2*loc.pairs≤(slots (store x)).length := by have h := hroom.slots; rw [hpd] at h; omega
      have hbuf : loc.touched.length≤(touched x).length := by rw [hlocSpec.touched_length]; have h := hroom.buffer; rw [hpd] at h; omega
      have hheap : HeapWords.room x.1 (x.1.1*sel.pops+(x.1.1+1)*ns.length) := by
        have hh := hroom.heap
        unfold HeapWords.room at hh ⊢
        rw [hqd,hpushd,Nat.mul_add,Nat.mul_add] at hh
        omega
      have hC : ((heapQ V).contents s.heap).length≤C := by
        rw [← hs.queueLen]
        have ha := hs.accounting
        have hp₁ := hstep.push_mono
        have hp₂ := hfinal.push_mono
        exact (show s.queueLen ≤ s.pushes by omega).trans (hp₁.trans (hp₂.trans hroom.count))
      have hC' : ((heapQ V).contents sel.queue).length+ns.length≤C := by
        have hlen := hselSpec.length_pops
        rw [← hs.queueLen] at hlen
        change ((heapQ V).contents sel.queue).length+sel.pops=s.queueLen at hlen
        have hq : next.queueLen=s.queueLen-sel.pops+ns.length := rfl
        have ha := hnextValid.accounting
        have h1 := hfinal.push_mono
        have h2 := hroom.count
        change ((heapQ V).contents sel.queue).length+ns.length≤C
        omega
      let N := globalStepCount sel loc
      let y := reverseStep^[N] x
      have h₁ : GlobalExec idx D x y s next N :=
        global_step_exec hD h hs hv hb (Nat.pos_of_ne_zero hz) hsel hselSpec hloc hlocSpec C hC hroom.depth hC' hcap hbuf hheap
      have hpre₁ : ZeroPrefix x N :=
        global_step_prefix hD h hs hv hb (Nat.pos_of_ne_zero hz) hsel hselSpec hloc hlocSpec C hC hroom.depth hC' hcap hbuf hheap
      have hroom' : RunRoom y next out C := by
        refine ⟨?_,?_,?_,hroom.count,h₁.depth_eq.symm ▸ hroom.depth⟩
        · rw [h₁.represented.represented.cursor,h₁.slots_eq]
          have hs' := hstep.fresh
          rw [hpn,Nat.add_sub_cancel_left] at hs'
          have hh := hroom.slots
          rw [h.represented.cursor,hpd] at hh
          omega
        · rw [h₁.buffer_eq]; have hh := hroom.buffer; rw [hpd] at hh; omega
        · have hh := hroom.heap
          unfold HeapWords.room at hh ⊢
          rw [h₁.depth_eq,h₁.heap_length]
          rw [hqd,hpushd,Nat.mul_add,Nat.mul_add] at hh
          have hu := h₁.heapUsed_le
          rw [hqn,hpushn,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left] at hu
          omega
      obtain ⟨M,h₂,hpre₂,he₂⟩ := ih h₁.represented hnextValid hnextArc hnextBal hnextFuel hrest hroom'
      have hc' := h₁.trans h₂ hstep.push_mono hfinal.push_mono hstep.pop_mono hfinal.pop_mono
      refine ⟨N+M,?_,ZeroPrefix.append hpre₁ hpre₂,?_⟩
      · have he : reverseStep^[N+M] x = reverseStep^[M] y := by rw [Nat.add_comm N M,Function.iterate_add_apply]
        rw [he]
        exact hc'
      · have hcount : N=sel.pops+loc.skipped+3*loc.pairs+2 := by unfold N globalStepCount; rw [hlocSpec.touched_length]; omega
        rw [hqn,hsn,hpn] at he₂
        rw [hcount]
        have := hstep.count
        omega

end BlockFlow.Impl.Shortcut.StoreWords
