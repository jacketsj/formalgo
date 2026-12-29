import BlockFlow.Impl.Fair.CorrectionWords.Data

/-! # Route on the reserved grid and recover the actual output grid -/

namespace BlockFlow.Impl.Fair.CorrectionWords
open Engine Engine.Library Engine.RationalWords BlockFlow.Spec BlockFlow.Gen WeightLoop
open BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute

variable {n m L D d w l r j : ℕ} {p : Data n m L} {a : Point n m}

namespace Room

variable (h : Room p a D d w l j)
include h

theorem divides_now : D ∣ p.D := (dvd_mul_right _ _).trans h.divides

theorem room : d ≤ p.B ∧ l+w ≤ p.B := by
  have hd := h.denominator
  have hw := h.magnitude
  unfold Trace.corrBits at hw
  omega

theorem solver (v : Valid p l r) : RoutingWords.Bounds (p.job a) p.B l p.B r p.k := by
  have hw : w ≤ p.B := (Nat.le_add_left _ _).trans h.room.2
  have hc := h.scaled.product.relax h.divides_now hw
  exact ⟨v.shape _,h.demand.relax h.divides_now hw,⟨hc,hc⟩,hc,v.eta,v.grid,v.vertices,
    v.edges,v.rounds,v.solver⟩

theorem route (v : Valid p l r) :
    ∃ y, evalRat (p.call a) = some (some y) ∧ Solve.decode y (p.reply a) :=
  DynamicRoute.source_result p.G p.rows (Data.mask n) a.demand (p.box a) (p.caps a)
    p.eta p.D p.B p.W (h.solver v)

-- Sketch: Apply the source contract at the actual capacity scale.
-- The directed mean's grid divides the factor for a complete step.
theorem flow (v : Valid p l r) {f : Fin m → ℚ}
    (he : evalRat (p.call a) = some (some (.inr f))) :
    Trace.Cells (D * Grid.factor p.k) w f := by
  have hr : Trace.Routes (Trace.routeBits p.B l p.B p.B r p.k) p.B p.k p.directed :=
    Trace.routes (B := p.B) p.G p.rows v.shape v.vertices v.edges v.rounds le_rfl
  have hw : w ≤ p.B := (Nat.le_add_left _ _).trans h.room.2
  have hc : Trace.Cells D w (p.caps a) := h.scaled.product
  have ht := hr (u := p.box a) (Data.mask n) (h.grid.mono h.room.1) hw h.demand ⟨hc,hc⟩ hc v.eta
  have hd : D * Grid.rounds p.k ∣ D * Grid.factor p.k := by
    rw [Grid.factor,Nat.mul_comm 2,← Nat.mul_assoc]
    exact dvd_mul_right _ _
  exact (ht.post _ he f rfl).relax hd le_rfl

end Room

end BlockFlow.Impl.Fair.CorrectionWords
