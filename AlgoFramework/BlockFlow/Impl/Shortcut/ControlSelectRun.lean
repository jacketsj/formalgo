import BlockFlow.Impl.Shortcut.ControlReverseHeap

/-! The physical select phase repeatedly pops exactly the
stale snapshots of `takeLiveFuel`. The first live snapshot
switches to phase two and the exact selected vertex label.
The same pop and comparison counts pay for the retained
heap arena's new rows. -/

namespace BlockFlow.Impl.Shortcut.StoreWords

open Engine Engine.Library Engine.Priority Engine.Library.ShortcutControlWords BlockFlow.Gen.Shortcut

variable {V : Type} [DecidableEq V] [Fintype V] {k : Nat}

structure SelectExec (idx : V ↪ Fin k) (x y : WordState) (sel : SelectResult (heapQ V)) : Prop where
  heap : heapRep idx y sel.queue
  phase_eq : phase y=2
  vertex_eq : vertex y=(idx sel.vertex).val
  flag_eq : flag y=flag x
  notification_eq : notificationCount y=0
  notification_zero : notificationCursor y=0
  store_eq : store y=store x
  active_eq : active y=active x
  touched_eq : touched y=touched x
  remaining_eq : remaining y=remaining x
  vertices_eq : vertices y=vertices x
  seed_eq : seedCursor y=seedCursor x
  pairs_eq : pairs y=pairs x
  skipped_eq : skipped y=skipped x
  pushes_eq : pushes y=pushes x
  pops_eq : pops y=pops x+sel.pops
  comparisons_eq : comparisons y=comparisons x+sel.charge
  heapUsed_le : y.1.2.2.1.1 ≤ x.1.2.2.1.1+x.1.1*sel.pops
  heapLength_eq : y.1.2.2.1.2.length=x.1.2.2.1.2.length
  frameLength_eq : y.1.2.2.2.length=x.1.2.2.2.length
  depth_eq : y.1.1=x.1.1
  fuel_eq : fuel y=fuel x-sel.pops

-- Sketch: Induct on the reference queue fuel. A node pop
-- yields the exact mapped heap and live test. A stale pop
-- decreases the logical heap length and the remaining
-- reserved arena credit by at most one merge depth; the
-- induction hypothesis continues from that physical state.
theorem select_run_exec {D : Nat} {idx : V ↪ Fin k} {x : WordState} {t : ArcStore V} (h : Rep D idx (store x) t)
    {on : V → Bool} (ha : activeRep idx x on) (hp : phase x=1)
    {q : Leftist.Heap (V × Nat)} (hq : heapRep idx x q) (hv : Leftist.Valid Prod.snd q)
    (C : Nat) (hC : (Leftist.contents q).length ≤ C) (hH : 2*Nat.clog 2 (C+1)+2 ≤ x.1.1)
    (fuel₀ : Nat) {sel : SelectResult (heapQ V)}
    (hr : takeLiveFuel (heapM V) on t.degrees fuel₀ q=some sel)
    (hcap : HeapWords.room x.1 (x.1.1*sel.pops)) :
    SelectExec idx x (reverseStep^[sel.pops] x) sel := by
  induction fuel₀ generalizing x q sel with
  | zero => simp [takeLiveFuel] at hr
  | succ j ih =>
    cases q with
    | empty => change (none : Option (SelectResult (heapQ V))) = some sel at hr; contradiction
    | node k' a l r =>
      obtain ⟨v,d⟩ := a
      let q' := (Leftist.merge Prod.snd l r).1
      let charge := (Leftist.merge Prod.snd l r).2
      have hvl : Leftist.Valid Prod.snd l := hv.2.2.1
      have hvr : Leftist.Valid Prod.snd r := hv.2.2.2.1
      obtain ⟨hqv,hperm,_⟩ := Leftist.merge_spec Prod.snd l r hvl hvr
      have hlen := hperm.length_eq
      simp only [List.length_append] at hlen
      have hlC : (Leftist.contents l).length ≤ C := by simp [Leftist.contents] at hC; omega
      have hrC : (Leftist.contents r).length ≤ C := by simp [Leftist.contents] at hC; omega
      have hq'C : (Leftist.contents q').length ≤ C := by
        change (Leftist.contents (Leftist.merge Prod.snd l r).1).length ≤ C
        simp [Leftist.contents] at hC
        omega
      have hdepth : Leftist.rank l+Leftist.rank r ≤ x.1.1 := by
        have hl := rank_cap hvl C x.1.1 hlC hH
        have hr := rank_cap hvr C x.1.1 hrC hH
        omega
      have he : (heapM V).pop (.node k' (v,d) l r) = some ((v,d),q',charge) := rfl
      simp only [takeLiveFuel,he,Option.bind_some] at hr
      change (if on v && decide (d=t.degrees v) then
          some (⟨v,q',1,charge⟩ : SelectResult (heapQ V))
        else (takeLiveFuel (heapM V) on t.degrees j q').bind (fun z => some ⟨z.vertex,z.queue,z.pops+1,z.charge+charge⟩)) = some sel at hr
      by_cases hl : on v=true ∧ d=t.degrees v
      · have hs : sel = ⟨v,q',1,charge⟩ := by
          rw [if_pos (by simp [hl.1,hl.2])] at hr
          exact Option.some.inj hr.symm
        subst sel
        have hcap' : HeapWords.room x.1 x.1.1 := by simpa using hcap
        have hstep := select_pop_step h ha hp hq hv hdepth hcap'
        simp only [hl.1,hl.2,decide_true,Bool.and_self,if_true] at hstep
        obtain ⟨hh,hphase,hvertex,hflag,hnotif,hcursor,hstore,hactive,htouch,hremain,hverts,hseed,hpairs,hskip,hpush,hpop,hcmp,hused,harr,hframe,hdep⟩ := hstep
        exact ⟨hh,hphase,hvertex,hflag,hnotif,hcursor,hstore,hactive,htouch,hremain,hverts,hseed,hpairs,hskip,hpush,hpop,hcmp,by simpa using hused,harr,hframe,hdep,reverse_fuel x⟩
      · rw [if_neg (by simpa using hl)] at hr
        cases hrest : takeLiveFuel (heapM V) on t.degrees j q' with
        | none => rw [hrest] at hr; contradiction
        | some tail =>
          have heq : sel = ⟨tail.vertex,tail.queue,tail.pops+1,tail.charge+charge⟩ := by
            rw [hrest] at hr
            exact Option.some.inj hr.symm
          subst sel
          have hcap' : HeapWords.room x.1 x.1.1 := by
            unfold HeapWords.room at hcap ⊢
            change x.1.2.2.1.1+x.1.1*(tail.pops+1) ≤ _ at hcap
            rw [Nat.mul_add,Nat.mul_one] at hcap
            omega
          have hstep := select_pop_step h ha hp hq hv hdepth hcap'
          have hfalse : (on v && decide (d=t.degrees v)) = false := by
            cases hh : on v <;> simp [hh] at hl ⊢ <;> assumption
          simp only [hfalse,Bool.false_eq_true,if_false] at hstep
          obtain ⟨hh,hphase,hvertex,hflag,hnotif,hcursor,hstore,hactive,htouch,hremain,hverts,hseed,hpairs,hskip,hpush,hpop,hcmp,hused,harr,hframe,hdep⟩ := hstep
          let y := reverseStep x
          change pops y = pops x+1 at hpop
          change comparisons y = comparisons x+charge at hcmp
          change y.1.2.2.1.1 ≤ x.1.2.2.1.1+x.1.1 at hused
          change y.1.1=x.1.1 at hdep
          have hstore' : Rep D idx (store y) t := hstore.symm ▸ h
          have hactive' : activeRep idx y on := by intro v; unfold activeAt; rw [hverts,hactive]; exact ha v
          have hH' : 2*Nat.clog 2 (C+1)+2 ≤ y.1.1 := hdep.symm ▸ hH
          have hcap'' : HeapWords.room y.1 (y.1.1*tail.pops) := by
            unfold HeapWords.room at hcap ⊢
            change x.1.2.2.1.1+x.1.1*(tail.pops+1) ≤ _ at hcap
            rw [Nat.mul_add,Nat.mul_one] at hcap
            rw [hdep,harr]
            exact (Nat.add_le_add_right hused _).trans (by omega)
          have hend := ih hstore' hactive' hphase hh hqv hq'C hH' hrest hcap''
          change SelectExec idx x (reverseStep^[tail.pops+1] x) _
          rw [Function.iterate_succ_apply]
          refine ⟨hend.heap,hend.phase_eq,hend.vertex_eq,hend.flag_eq.trans hflag,hend.notification_eq,hend.notification_zero,
            hend.store_eq.trans hstore,hend.active_eq.trans hactive,hend.touched_eq.trans htouch,hend.remaining_eq.trans hremain,
            hend.vertices_eq.trans hverts,hend.seed_eq.trans hseed,hend.pairs_eq.trans hpairs,hend.skipped_eq.trans hskip,hend.pushes_eq.trans hpush,
            ?_,?_,?_,hend.heapLength_eq.trans harr,hend.frameLength_eq.trans hframe,hend.depth_eq.trans hdep,?_⟩
          · change pops (reverseStep^[tail.pops] y) = pops x+(tail.pops+1)
            rw [hend.pops_eq,hpop]; omega
          · change comparisons (reverseStep^[tail.pops] y) = comparisons x+(tail.charge+charge)
            rw [hend.comparisons_eq,hcmp]; omega
          · have he := hend.heapUsed_le
            rw [hdep] at he
            change (reverseStep^[tail.pops] y).1.2.2.1.1 ≤ x.1.2.2.1.1+x.1.1*(tail.pops+1)
            rw [Nat.mul_add,Nat.mul_one]
            omega
          · change fuel (reverseStep^[tail.pops] y) = fuel x-(tail.pops+1)
            rw [hend.fuel_eq,show fuel y=fuel x-1 from reverse_fuel x]; omega

end BlockFlow.Impl.Shortcut.StoreWords
