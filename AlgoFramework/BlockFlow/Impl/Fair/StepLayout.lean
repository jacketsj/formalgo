import BlockFlow.Impl.Fair.StepBounds

/-! # Identify the physical branch and the request issued by a live step -/

namespace BlockFlow.Impl.Fair.StepWords
open Engine Engine.RationalWords BlockFlow.Spec BlockFlow.Gen WeightLoop

namespace Data
variable {n m L : ℕ} (p : Data n m L) (a : IterationData ℚ n m)

theorem stopped_iff : stopped (p.probed a) ↔ p.residual a ≤ 0 := by
  have he := le_encode (p.residual a) 0
  have h0 : encode 0 = ((0,0),1) := rfl
  rw [h0] at he
  simpa [le,FixedGrid.le,FixedGrid.scale,stopped,probed] using Bool.eq_iff_iff.mp he

theorem target_eq :
    target (p.probed a) = TargetWords.input p.s p.t (p.residual a) p.W := by
  have hn : (p.probed a).1.2.2.2.2.1.1.length = n := by
    simp [probed,input,ResidualBoxWords.input,ProgressWords.input,SweepWords.marks]
  rw [target,hn]
  rfl

theorem publish_eq (b : IterationData ℚ n m) :
    publish (AdvanceWords.active b,2^p.W,p.saved a) = (1,p.input b) := rfl

end Data

namespace Live
variable {n m L D d w l r : ℕ} {p : Data n m L} {a : IterationData ℚ n m}
  (h : Live p a D d w l) (v : Valid p l r)
include h v

theorem test_eq : test (p.input a) = p.probed a :=
  Prod.ext ((h.prep v).exact_output p.graph a.cut) rfl

theorem target_output :
    TargetWords.output (target (p.probed a)) =
      (encode (p.residual a/2),List.ofFn (encode ∘ p.demand a)) := by
  have hd := h.denominator
  have hw := h.magnitude
  unfold Trace.advanceBits at hw
  have hs := v.space
  rw [Data.target_eq]
  exact TargetWords.output_eq _ _ _ (h.residual v) h.grid (by omega)

theorem ready_eq : ready (p.probed a) = (p.request a,p.extra a) := by
  simp only [ready,wait,h.target_output v]
  refine Prod.ext rfl (Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext ?_ rfl)) rfl) rfl)
  exact List.length_ofFn

theorem next_eq {y : (Vector Bool n) ⊕ (Fin m → ℚ)}
    (he : evalRat (p.call a) = some (some y)) (hy : Solve.decode y (p.reply a)) :
    next (p.request a,p.extra a) = (1,p.input (p.advance a y)) := by
  have hg := h.denominator
  have hw := h.magnitude
  unfold Trace.advanceBits at hw
  have hs := v.space
  have step : AdvanceWords.output
      (AdvanceWords.input p.graph a (p.box a) (p.residual a/2) p.W (p.reply a)) =
      AdvanceWords.active (p.advance a y) := by
    cases y with
    | inl X =>
      exact AdvanceWords.cut_eq _ _ _ _ hy (h.box v) h.grid v.edges (by omega)
    | inr f =>
      have hf := h.flow v he
      have hd := h.grid.mul (show GridSize (1+l) (Grid.factor p.k) from
        ⟨Grid.factor_pos _,Grid.factor_bound v.rounds⟩)
      have hm : D*2 ∣ D*Grid.factor p.k := by
        rw [Grid.factor,← Nat.mul_assoc]
        exact dvd_mul_right _ _
      exact AdvanceWords.flow_eq _ _ _ _ hy
        (h.state.relax (dvd_mul_right _ _) (by omega))
        ((h.half v).enlarge hm) hf hd (by omega)
  change publish (AdvanceWords.output _,2^p.W,p.saved a) = _
  exact (congrArg (fun x => publish (x,2^p.W,p.saved a)) step).trans (p.publish_eq a _)

end Live

end BlockFlow.Impl.Fair.StepWords
