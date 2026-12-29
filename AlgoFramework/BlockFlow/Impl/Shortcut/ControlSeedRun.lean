import BlockFlow.Impl.Shortcut.ControlReverseHeap
import BlockFlow.Impl.Shortcut.ControlNotifyRead
import BlockFlow.Impl.Shortcut.Embed
import Engine.Library.ShortcutSeedWords

/-! Initial snapshots are inserted in the source batch's
right-to-left index order using exactly one physical
microstep per vertex. The prepared queue and frame arena
remain reserved throughout. -/

namespace BlockFlow.Impl.Shortcut.StoreWords

open Engine Engine.Library Engine.Priority Engine.Library.ShortcutControlWords BlockFlow.Gen.Shortcut

variable {n : Nat}

def seedLabels (n j : Nat) : List (TerminalVertex n) := (TerminalVertex.originalList n).take j

-- Sketch: A seed prefix of length j+1 is the prefix of
-- length j followed by the next inner-copy vertex.
theorem seedLabels_succ (n j : Nat) (hj : j<n) : seedLabels n (j+1) = seedLabels n j ++ [.inner ⟨j,hj⟩] := by
  unfold seedLabels TerminalVertex.originalList
  rw [List.take_succ_eq_append_getElem (by simpa using hj)]
  simp

structure SeedExec (x y : WordState) (q : (heapQ (TerminalVertex n)).Rep) (count charge : Nat) : Prop where
  heap : heapRep (BlockFlow.Impl.Shortcut.terminalIndex n) y q
  phase_eq : phase y=0
  flag_eq : flag y=flag x
  vertex_eq : vertex y=vertex x
  vertices_eq : vertices y=vertices x
  remaining_eq : remaining y=remaining x
  cursor_eq : seedCursor y=seedCursor x+count
  store_eq : store y=store x
  active_eq : active y=active x
  touched_eq : touched y=touched x
  notification_eq : notificationCount y=notificationCount x
  notification_zero : notificationCursor y=notificationCursor x
  pairs_eq : pairs y=pairs x
  skipped_eq : skipped y=skipped x
  pushes_eq : pushes y=pushes x+count
  pops_eq : pops y=pops x
  comparisons_eq : comparisons y=comparisons x+charge
  heapUsed_le : y.1.2.2.1.1 ≤ x.1.2.2.1.1+(x.1.1+1)*count
  heapLength_eq : y.1.2.2.1.2.length=x.1.2.2.1.2.length
  frameLength_eq : y.1.2.2.2.length=x.1.2.2.2.length
  depth_eq : y.1.1=x.1.1
  fuel_eq : fuel y=fuel x-count

-- Sketch: Counted seed pushes compose, with exact additive
-- comparison counts and capacity and fuel consumption.
theorem SeedExec.trans {x y z : WordState} {q r : (heapQ (TerminalVertex n)).Rep} {i j a b : Nat}
    (h : SeedExec x y q i a) (g : SeedExec y z r j b) : SeedExec x z r (i+j) (a+b) := by
  refine ⟨g.heap,g.phase_eq,g.flag_eq.trans h.flag_eq,g.vertex_eq.trans h.vertex_eq,g.vertices_eq.trans h.vertices_eq,
    g.remaining_eq.trans h.remaining_eq,?_,g.store_eq.trans h.store_eq,g.active_eq.trans h.active_eq,g.touched_eq.trans h.touched_eq,
    g.notification_eq.trans h.notification_eq,g.notification_zero.trans h.notification_zero,g.pairs_eq.trans h.pairs_eq,g.skipped_eq.trans h.skipped_eq,?_,g.pops_eq.trans h.pops_eq,?_,?_,g.heapLength_eq.trans h.heapLength_eq,g.frameLength_eq.trans h.frameLength_eq,g.depth_eq.trans h.depth_eq,?_⟩
  · rw [g.cursor_eq,h.cursor_eq]; omega
  · rw [g.pushes_eq,h.pushes_eq]; omega
  · rw [g.comparisons_eq,h.comparisons_eq]; omega
  · rw [Nat.mul_add]
    have hh := g.heapUsed_le; rw [h.depth_eq] at hh
    exact hh.trans (by have := h.heapUsed_le; omega)
  · rw [g.fuel_eq,h.fuel_eq]; omega

theorem SeedExec.refl {x : WordState} {q : (heapQ (TerminalVertex n)).Rep} (hh : heapRep (BlockFlow.Impl.Shortcut.terminalIndex n) x q) (hp : phase x=0) : SeedExec x x q 0 0 :=
  ⟨hh,hp,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,by simp,rfl,rfl,rfl,rfl⟩

-- Sketch: The reverse cursor index is n−1−cursor. Its
-- inner-copy label has the same numeric address, so the
-- source and physical singleton insertions coincide.
theorem seed_step_exec {D : Nat} {x : WordState} {t : ArcStore (TerminalVertex n)} (h : Rep D (BlockFlow.Impl.Shortcut.terminalIndex n) (store x) t)
    (hp : phase x=0) (hn : vertices x=n) {q : (heapQ (TerminalVertex n)).Rep}
    (hh : heapRep (BlockFlow.Impl.Shortcut.terminalIndex n) x q) (hv : (heapQ (TerminalVertex n)).Valid q)
    (v : Fin n) (hcursor : seedCursor x<vertices x) (hread : vertices x-1-seedCursor x=v.val)
    (hd : 1+Leftist.rank q ≤ x.1.1) (hcap : HeapWords.room x.1 (1+x.1.1)) :
    let b := (heapM (TerminalVertex n)).push (.inner v,t.degrees (.inner v)) q
    SeedExec x (reverseStep x) b.1 1 b.2 := by
  have hneed : reversePushNeeded x := Or.inl ⟨hp,hcursor⟩
  have hprep : (reversePrepare x).1.2 = HeapWords.item (fun w => (BlockFlow.Impl.Shortcut.terminalIndex n w).val) (.inner v,t.degrees (.inner v)) := by
    unfold reversePrepare
    change (if phase x=0 then vertices x-1-seedCursor x else reverseNotification x,ShortcutStoreWords.degree (store x) (if phase x=0 then vertices x-1-seedCursor x else reverseNotification x)) = _
    rw [if_pos hp,hread]
    have he := h.deg (.inner v)
    change ShortcutStoreWords.degree (store x) v.val = _ at he
    rw [he]
    rfl
  obtain ⟨hrep,hcmp,hused,hlen,hfr,hdep⟩ := reverse_push_exact hh hv _ hprep hd hcap
  have hstep : reverseStep x=reversePush x := by simp [reverseStep,hneed]
  rw [hstep]
  have hseed : seedCursor (reversePush x)=seedCursor x+1 := by change (if phase x=0 then seedCursor x+1 else seedCursor x)=_; rw [if_pos hp]
  have hcur : notificationCursor (reversePush x)=notificationCursor x := by change (if phase x=3 then notificationCursor x+1 else notificationCursor x)=_; rw [if_neg (by omega)]
  exact ⟨hrep,hp,rfl,rfl,rfl,rfl,hseed,rfl,rfl,rfl,rfl,hcur,rfl,rfl,rfl,rfl,hcmp,by omega,hlen,hfr,hdep,rfl⟩

-- Sketch: Induct on the number of unvisited seed vertices.
-- The reverse cursor visits the last of the remaining list,
-- and the measured right-to-left batch consumes its last
-- entry before the rest. Each new queue is valid and its
-- length plus the remaining seed count stays within C.
theorem seed_run_exec {D : Nat} {x : WordState} {t : ArcStore (TerminalVertex n)} (h : Rep D (BlockFlow.Impl.Shortcut.terminalIndex n) (store x) t)
    (hp : phase x=0) (hn : vertices x=n) {q : (heapQ (TerminalVertex n)).Rep}
    (hh : heapRep (BlockFlow.Impl.Shortcut.terminalIndex n) x q) (hv : (heapQ (TerminalVertex n)).Valid q)
    (j : Nat) (hc : seedCursor x+j=n) (C : Nat) (hC : ((heapQ (TerminalVertex n)).contents q).length+j ≤ C)
    (hH : 2*Nat.clog 2 (C+1)+2 ≤ x.1.1) (hroom : HeapWords.room x.1 ((x.1.1+1)*j)) :
    let b := (heapQ (TerminalVertex n)).pushAllMeasured (heapM (TerminalVertex n)).push ((seedLabels n j).map (fun w => (w,t.degrees w))) q
    SeedExec x (reverseStep^[j] x) b.1 j b.2 := by
  induction j generalizing x q with
  | zero => exact SeedExec.refl hh hp
  | succ j ih =>
    have hj : j<n := by omega
    let v : Fin n := ⟨j,hj⟩
    let b := (heapM (TerminalVertex n)).push (.inner v,t.degrees (.inner v)) q
    let y := reverseStep x
    have hcur : seedCursor x<vertices x := by omega
    have hread : vertices x-1-seedCursor x=v.val := by change _=j; omega
    have hcap : HeapWords.room x.1 (1+x.1.1) := by
      unfold HeapWords.room at hroom ⊢
      rw [Nat.mul_add,Nat.mul_one] at hroom
      omega
    have hd : 1+Leftist.rank q ≤ x.1.1 := by
      have hr := rank_cap hv C x.1.1 ((Nat.le_add_right _ _).trans hC) hH
      omega
    have hone : SeedExec x y b.1 1 b.2 := seed_step_exec h hp hn hh hv v hcur hread hd hcap
    have hbq := (heapQ (TerminalVertex n)).push_spec (q := q) (TerminalVertex.inner v,t.degrees (.inner v)) hv
    have hbe : b.1=(heapQ (TerminalVertex n)).push (.inner v,t.degrees (.inner v)) q := (heapM (TerminalVertex n)).push_eq _ _
    have hb_valid : (heapQ (TerminalVertex n)).Valid b.1 := hbe.symm ▸ hbq.1
    have hb_len : ((heapQ (TerminalVertex n)).contents b.1).length = ((heapQ (TerminalVertex n)).contents q).length+1 := by rw [hbe]; simpa [Nat.add_comm] using hbq.2.length_eq
    have hC' : ((heapQ (TerminalVertex n)).contents b.1).length+j≤C := by rw [hb_len]; omega
    have hroom' : HeapWords.room y.1 ((y.1.1+1)*j) := by
      unfold HeapWords.room at hroom ⊢
      rw [hone.depth_eq,hone.heapLength_eq]
      rw [Nat.mul_add,Nat.mul_one] at hroom
      exact (Nat.add_le_add_right hone.heapUsed_le _).trans (by omega)
    have hcursor' : seedCursor y+j=n := by rw [hone.cursor_eq]; omega
    have h' : Rep D (BlockFlow.Impl.Shortcut.terminalIndex n) (store y) t := hone.store_eq.symm ▸ h
    have hend := ih h' hone.phase_eq (hone.vertices_eq.trans hn) hone.heap hb_valid hcursor' hC' (hone.depth_eq.symm ▸ hH) hroom'
    have hboth := hone.trans hend
    rw [seedLabels_succ n j hj,List.map_append,push_batch_append,Function.iterate_succ_apply]
    change SeedExec x (reverseStep^[j] y) ((heapQ (TerminalVertex n)).pushAllMeasured (heapM (TerminalVertex n)).push ((seedLabels n j).map (fun w => (w,t.degrees w))) b.1).1 (j+1) (((heapQ (TerminalVertex n)).pushAllMeasured (heapM (TerminalVertex n)).push ((seedLabels n j).map (fun w => (w,t.degrees w))) b.1).2+(b.2+0))
    simpa [Nat.add_comm] using hboth

end BlockFlow.Impl.Shortcut.StoreWords
