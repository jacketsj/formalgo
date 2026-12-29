import BlockFlow.Impl.Fair.StepData

/-! # Derive local width obligations from the live outer state -/

namespace BlockFlow.Impl.Fair.StepWords
open Engine Engine.RationalWords BlockFlow.Spec BlockFlow.Gen WeightLoop

namespace Live
variable {n m L D d w l r : ℕ} {p : Data n m L} {a : IterationData ℚ n m}
  (h : Live p a D d w l) (v : Valid p l r)
include h v

theorem prep :
    ResidualPrep.Bounds p.base a.flow p.theta D d l w (p.B+p.B+1) p.W := by
  have hg := h.denominator
  have hw := h.magnitude
  unfold Trace.advanceBits at hw
  have hs := v.space
  exact ⟨h.capacity,h.state.1,v.theta.mono (by omega),h.grid,v.edges,by omega,
    v.registers,by omega⟩

theorem box : Trace.Box D (w+1) (p.box a) :=
  (h.prep v).box p.graph a.cut

theorem residual : GridValue D (l+(w+1)) (p.residual a) :=
  (h.prep v).gridValue p.graph a.cut

theorem half : GridValue (D*2) (l+(w+1)) (p.residual a/2) :=
  TargetWords.half_grid _ (h.residual v)

theorem demand : Trace.Cells (D*2) (l+(w+1)) (p.demand a) :=
  TargetWords.demand_grid _ _ _ (h.residual v)

theorem solver : RoutingWords.Bounds (p.job a) (p.B+1) l p.B r p.k := by
  have hv := h.magnitude
  unfold Trace.advanceBits at hv
  have hw : (p.job a).w = p.B := rfl
  have he : D*2 ∣ p.D*2 := Nat.mul_dvd_mul h.divides (dvd_refl _)
  exact ⟨v.shape a.cut,(h.demand v).relax he (by omega),
    (h.box v).relax (dvd_mul_of_dvd_left h.divides 2) (by omega),
    h.capacity.relax (dvd_mul_of_dvd_left h.divides 2) (by omega),v.eta,
    v.grid.mul (show GridSize 1 2 by constructor <;> decide),v.vertices,v.edges,v.rounds,v.solver⟩

theorem route :
    ∃ y, evalRat (p.call a) = some (some y) ∧ Solve.decode y (p.reply a) :=
  DynamicRoute.source_result p.graph p.rows a.cut (p.demand a) (p.box a) p.base
    p.eta (p.D*2) p.B p.W (h.solver v)

-- Sketch: The mathematical route acts on the actual doubled grid, even
-- though the physical representation chose a larger common multiple.
theorem flow {f : Fin m → ℚ} (hy : evalRat (p.call a) = some (some (.inr f))) :
    Trace.Cells (D * Grid.factor p.k) (l+(w+1)) f := by
  have hv := h.magnitude
  unfold Trace.advanceBits at hv
  have hg := h.denominator
  have hd := h.grid.mul (show GridSize 1 2 by constructor <;> decide)
  have hr : Trace.Routes (Trace.routeBits p.B l p.B p.B r p.k) p.B p.k p.directed :=
    Trace.routes (B := p.B) p.graph p.rows v.shape v.vertices v.edges v.rounds le_rfl
  have ht := hr a.cut (hd.mono (by omega)) (show l+(w+1) ≤ p.B by omega)
    (h.demand v) ((h.box v).relax (dvd_mul_right D 2) (by omega))
    (h.capacity.relax (dvd_mul_right D 2) (by omega)) v.eta
  rw [Grid.factor,← Nat.mul_assoc]
  exact ht.post _ hy f rfl

theorem next_state {z : IterationData ℚ n m ⊕ IterationData ℚ n m}
    (hz : evalRat (p.source a) = some (some z)) :
    Trace.State (D * Grid.factor p.k) (w + Trace.advanceBits l) (Sum.elim id id z) := by
  have hr : Trace.Routes (Trace.routeBits p.B l p.B p.B r p.k + (4*p.B+6)) p.B p.k p.directed :=
    Trace.routes (B := p.B) p.graph p.rows v.shape v.vertices v.edges v.rounds
    (Nat.le_add_right _ (4*p.B+6))
  have hs := Trace.step p.graph hr p.s p.t v.theta v.eta h.capacity h.state h.grid
    v.edges v.rounds h.denominator h.magnitude (Nat.le_add_left _ _)
  exact hs.post _ hz z rfl

end Live

end BlockFlow.Impl.Fair.StepWords
