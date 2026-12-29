import BlockFlow.Impl.Shortcut.ControlNotifyRead

/-! A notification visit either pushes one exact current
snapshot or skips an inactive endpoint. The physical reverse
cursor advances once regardless; all arc and active storage
are retained. -/

namespace BlockFlow.Impl.Shortcut.StoreWords

open Engine Engine.Library Engine.Priority Engine.Library.ShortcutControlWords BlockFlow.Gen.Shortcut

variable {V : Type} [DecidableEq V] [Fintype V] {k : Nat}

structure NotifyExec (idx : V ↪ Fin k) (x y : WordState) (q : (heapQ V).Rep) (visits count charge : Nat) : Prop where
  heap : heapRep idx y q
  phase_eq : phase y=3
  flag_eq : flag y=flag x
  vertex_eq : vertex y=vertex x
  vertices_eq : vertices y=vertices x
  remaining_eq : remaining y=remaining x
  seed_eq : seedCursor y=seedCursor x
  store_eq : store y=store x
  active_eq : active y=active x
  touched_eq : touched y=touched x
  notification_eq : notificationCount y=notificationCount x
  cursor_eq : notificationCursor y=notificationCursor x+visits
  pairs_eq : pairs y=pairs x
  skipped_eq : skipped y=skipped x
  pushes_eq : pushes y=pushes x+count
  pops_eq : pops y=pops x
  comparisons_eq : comparisons y=comparisons x+charge
  heapUsed_le : y.1.2.2.1.1 ≤ x.1.2.2.1.1+(x.1.1+1)*count
  heapLength_eq : y.1.2.2.1.2.length=x.1.2.2.1.2.length
  frameLength_eq : y.1.2.2.2.length=x.1.2.2.2.length
  depth_eq : y.1.1=x.1.1
  fuel_eq : fuel y=fuel x-visits

-- Sketch: Consecutive visits share the same retained
-- fields and depth. Add their visit, push and comparison
-- counts to combine their occupied arena bound.
theorem NotifyExec.trans {idx : V ↪ Fin k} {x y z : WordState} {q r : (heapQ V).Rep} {i j a b c d : Nat}
    (h : NotifyExec idx x y q i a c) (g : NotifyExec idx y z r j b d) :
    NotifyExec idx x z r (i+j) (a+b) (c+d) := by
  refine ⟨g.heap,g.phase_eq,g.flag_eq.trans h.flag_eq,g.vertex_eq.trans h.vertex_eq,g.vertices_eq.trans h.vertices_eq,
    g.remaining_eq.trans h.remaining_eq,g.seed_eq.trans h.seed_eq,g.store_eq.trans h.store_eq,g.active_eq.trans h.active_eq,
    g.touched_eq.trans h.touched_eq,g.notification_eq.trans h.notification_eq,?_,g.pairs_eq.trans h.pairs_eq,g.skipped_eq.trans h.skipped_eq,?_,g.pops_eq.trans h.pops_eq,?_,?_,g.heapLength_eq.trans h.heapLength_eq,g.frameLength_eq.trans h.frameLength_eq,g.depth_eq.trans h.depth_eq,?_⟩
  · rw [g.cursor_eq,h.cursor_eq]; omega
  · rw [g.pushes_eq,h.pushes_eq]; omega
  · rw [g.comparisons_eq,h.comparisons_eq]; omega
  · rw [Nat.mul_add]
    have hh := g.heapUsed_le
    rw [h.depth_eq] at hh
    exact hh.trans (by have := h.heapUsed_le; omega)
  · rw [g.fuel_eq,h.fuel_eq]; omega

theorem NotifyExec.refl {idx : V ↪ Fin k} {x : WordState} {q : (heapQ V).Rep} (hh : heapRep idx x q) (hp : phase x=3) :
    NotifyExec idx x x q 0 0 0 := by
  exact ⟨hh,hp,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,by simp,rfl,rfl,rfl,rfl⟩

-- Sketch: The reverse cursor's next vertex is supplied by
-- the pending-list read theorem. An active endpoint takes
-- exactly one mapped-heap insertion, while an inactive
-- endpoint takes the ordinary one-cursor skip.
theorem notify_live_step {D : Nat} {idx : V ↪ Fin k} {x : WordState} {t : ArcStore V} (h : Rep D idx (store x) t)
    {on : V → Bool} (ha : activeRep idx x on) (hp : phase x=3) {q : (heapQ V).Rep}
    (hh : heapRep idx x q) (hv : (heapQ V).Valid q) {v : V}
    (hcursor : notificationCursor x<notificationCount x) (hread : reverseNotification x=(idx v).val)
    (hl : on v=true) (hd : 1+Leftist.rank q ≤ x.1.1) (hcap : HeapWords.room x.1 (1+x.1.1)) :
    let b := (heapM V).push (v,t.degrees v) q
    NotifyExec idx x (reverseStep x) b.1 1 1 b.2 := by
  have hact := (ha v).mpr hl
  have hn : reversePushNeeded x := by exact Or.inr ⟨hp,hcursor,hread.symm ▸ hact⟩
  have hprep : (reversePrepare x).1.2 = HeapWords.item (fun v => (idx v).val) (v,t.degrees v) := by
    unfold reversePrepare
    change ((if phase x=0 then _ else reverseNotification x),ShortcutStoreWords.degree (store x) (if phase x=0 then _ else reverseNotification x)) = _
    rw [if_neg (by omega : phase x≠0),hread,h.deg]
    rfl
  obtain ⟨hrep,hcmp,hused,hlen,hfr,hdep⟩ := reverse_push_exact hh hv _ hprep hd hcap
  have hstep : reverseStep x=reversePush x := by simp [reverseStep,hn]
  rw [hstep]
  have hseed : seedCursor (reversePush x)=seedCursor x := by change (if phase x=0 then seedCursor x+1 else seedCursor x)=_; rw [if_neg (by omega)]
  have hcur : notificationCursor (reversePush x)=notificationCursor x+1 := by change (if phase x=3 then notificationCursor x+1 else notificationCursor x)=_; rw [if_pos hp]
  exact ⟨hrep,hp,rfl,rfl,rfl,rfl,hseed,rfl,rfl,rfl,rfl,hcur,rfl,rfl,rfl,rfl,hcmp,by omega,hlen,hfr,hdep,rfl⟩

-- Sketch: The inactive test prevents a heap push; the
-- ordinary notification branch increments only its cursor
-- and decreases fuel once.
theorem notify_dead_step {idx : V ↪ Fin k} {x : WordState} {on : V → Bool} (ha : activeRep idx x on)
    (hp : phase x=3) (hf : flag x=0) {q : (heapQ V).Rep} (hh : heapRep idx x q) {v : V}
    (hcursor : notificationCursor x<notificationCount x) (hread : reverseNotification x=(idx v).val)
    (hl : on v≠true) : NotifyExec idx x (reverseStep x) q 1 0 0 := by
  have hn : ¬ reversePushNeeded x := by
    intro h
    rcases h with h | h
    · omega
    · have hact := h.2.2
      rw [hread] at hact
      exact hl ((ha v).mp hact)
  have he : reverseStep x=skipNotify x := by simp [reverseStep,hn,needPop,plainStep,hp,hcursor,skipNotify]
  rw [he]
  exact ⟨hh,rfl,hf.symm,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,by simp [skipNotify,plain],rfl,rfl,rfl,rfl⟩

end BlockFlow.Impl.Shortcut.StoreWords
